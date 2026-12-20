module
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Induced
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection

public section

namespace OAI.NumberTheory.BSD.RADCOM.C10.Hut
open Sheet C09 Weaver OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}

private lemma grille_of {Y Z : W.N.Ob} {D : W.N.Cut} (d : D ≤ Y.full * Z.full)
    (h : ∀ X ≤ Y.full * Z.full,
      (∀ U, Y.Grid Z U → D ≤ U → X ≤ U) → X ≤ D) :
    Y.Grille Z D where
  le := d
  approx ε hp := by
    let f := fun i : {U // Y.Grid Z U ∧ D ≤ U} => i.val
    let V := Y.full * Z.full
    have e : meets V f = D := by
      apply le_antisymm (h _ (meets_le_self ..)
        (fun U g l => meets_le V f ⟨U,g,l⟩))
      exact le_meets d fun i => i.property.2
    have t := (tendsto_meetsFin V f).len
    rw [e] at t
    obtain ⟨s,k⟩ := (t.eventually (gt_mem_nhds (lt_add_of_pos_right _ hp))).exists
    refine ⟨_, ?_, e.ge.trans (meets_le_meetsFin V f s), k⟩
    have g : Y.Grid Z V := by simpa using Ob.Grid.cross (X := Y) (Y := Z) le_rfl le_rfl
    exact pred_meetsFin g (fun i _ _ hz => hz.inf i.property.1)

variable (h : Hut W G a) (x : NW)

lemma passive_cut (k l b b' p) :
    W.νη.cut ((h.kit x).passive k l b b' p) =
      (h.L.tape (ochre k) b).diag (h.L.tape (ochre l) b') (p.profile G) :=
  (h.L.clear_diag ..).νη_nCut

lemma passive_grille (k l b b' p) :
    ((h.kit x).passiveWindow k b).Grille ((h.kit x).passiveWindow l b')
      ((h.kit x).passive k l b b' p) := by
  rw [h.passive_window, h.passive_window]
  let Y := h.L.port (ochre k) b
  let Z := h.L.port (ochre l) b'
  have d : (h.kit x).passive k l b b' p ≤ (Y*Z).full := (h.L.clear_diag ..).nCut_le
  apply grille_of
  · rwa [← Ob.full_mul]
  intro X v j
  rw [← Ob.full_mul] at v
  rw [← W.νη.cut_le_cutT v d, h.passive_cut, ← h.L.diag_shade]
  apply Kernel.le_diag
  intro F H r

  obtain ⟨U,u,eu⟩ := (W.clear_iff_νη Y _).mp (h.L.clear_shade (ochre k) b F)
  obtain ⟨V,g,eg⟩ := (W.clear_iff_νη Z _).mp (h.L.clear_shade (ochre l) b' H)
  have l₁ : U * Z.full ≤ (Y*Z).full := Cut.mul_le_full u le_rfl
  have l₂ : Y.full * V ≤ (Y*Z).full := Cut.mul_le_full le_rfl g
  have eq : W.νη.cut (U * Z.full ⊔ Y.full * V) =
      (h.L.shade (ochre k) b).rect (h.L.shade (ochre l) b') F H := by
    rw [W.νη.cut_sup, W.νη.cut_mul, W.νη.cut_mul, W.νη.cut_fullT, W.νη.cut_fullT, eu, eg]
    rfl
  rw [← eq, W.νη.cut_le_cutT v (sup_le l₁ l₂)]
  apply j _ (.cross u g)
  rw [← W.νη.cut_le_cutT d (sup_le l₁ l₂), h.passive_cut, ← h.L.diag_shade, eq]
  exact Kernel.diag_le_rect _ _ r

omit [W.Core] in
/-- Cutting by a cylinder on untouched slots through an exit that is injective on
the allowed opposite domain. -/
private lemma cyl_map {Y : W.G.Ob} {D : W.G.Cut} (d : D ≤ Y.full) {f : W.G.Arr}
    {S : W.G.Cut} (s : S ≤ f.src.full) (e : f.dropLen S = 0)
    {U : W.G.Cut} (u : U ≤ Y.full * S) :
    (Y.id * f).map (U ⊓ D * f.src.full) =
      (Y.id * f).map U ⊓ D * f.tgt.full := by
  have pre : U ⊓ D * f.src.full = U ⊓ D * S := by
    rw [← inf_eq_left.mpr u, inf_assoc, Cut.mul_inf_mul_cut le_rfl d s le_rfl,
      inf_eq_right.mpr d, inf_eq_left.mpr s, inf_eq_left.mpr u]
  have post : (Y.id * f).map U ≤ Y.full * f.map S :=
    ((Y.id * f).map_mono u).trans_eq (Arr.map_id_mul le_rfl s)
  rw [pre, Arr.map_inf_in _ _ u (mul_le_mul' d le_rfl), Arr.map_id_mul d s,
    ← inf_eq_left.mpr post]
  conv_rhs =>
    rw [inf_assoc, Cut.mul_inf_mul_cut le_rfl d (Arr.map_le_full ..) le_rfl,
      inf_eq_right.mpr d, inf_eq_left.mpr (Arr.map_le_full ..)]
  · rw [inf_eq_left.mpr post]
  · rw [Arr.src_mul, Ob.src_id]
    exact Cut.mul_le_full le_rfl s
  · rw [Arr.dropLen_id_mul _ s, e, mul_zero]

section Pair

variable {L : Weaver W G} [L.Ready] {ι : Type} [Finite ι]
variable (c : L.Cloth ι) {i j : ι}

private lemma sec_pair (n : i ≠ j) (E) :
    c.sec E ≤ (c.fiber i * c.fiber j).full * (c.erase₂ i j).sec (E.submatrix Subtype.val) := by
  let f : {z // z ≠ i ∧ z ≠ j} ↪ {z // z ≠ i} :=
    ⟨fun z => ⟨z.val, z.property.1⟩, by intro _ _ e; apply Subtype.ext; simpa using e⟩
  have r : Removes ⟨j,n.symm⟩ f :=
    ⟨fun z e => z.property.2 (congrArg Subtype.val e),
     fun z ne => ⟨⟨_,z.property,fun e => ne (Subtype.ext e)⟩,rfl⟩⟩
  rw [Ob.full_mul, mul_assoc]
  exact (c.sec_le_peel (removesSubtype i) E).trans
    (mul_le_mul' le_rfl ((c.erase i).sec_le_peel r _))

private lemma cut_edge (n : i ≠ j) (E F : Edges ι (Profile G)) (R : Profile G)
    (z : E i j = 0) (p : F i j = R)
    (g : ∀ k l, (k,l) ≠ (i,j) → (k,l) ≠ (j,i) → F k l = E k l) :
    c.sec F = c.sec E ⊓ c.edge i j R := by
  subst R
  refine le_antisymm (le_inf (c.sec_anti ?_) (c.sec_le_edge F n))
    (c.le_sec.mpr ⟨inf_le_left.trans (c.sec_le E), ?_⟩)
  · intro k l
    by_cases a : (k,l) = (i,j)
    · cases a; rw [z]; exact zero_le
    by_cases b : (k,l) = (j,i)
    · cases b; rw [← E.flip, z, star_zero]; exact zero_le
    exact (g k l a b).ge
  · intro k l t
    by_cases a : (k,l) = (i,j)
    · cases a; exact inf_le_right
    by_cases b : (k,l) = (j,i)
    · cases b; rw [c.edge_flip F t]; exact inf_le_right
    rw [g k l a b]
    exact inf_le_left.trans (c.sec_le_edge E t)

omit [Finite ι] in
private lemma germ_wide (P) (h : c.width i ≤ (P i).size) :
    W.νη.arr (c.sprout P i) = (c.fiber i).id := by
  rw [Cloth.sprout, L.shoot_full _ _ _ h]
  exact W.νη.arr_idT _

end Pair

variable {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)

lemma q_plus (i j : A.K) (n : i ≠ j) (z : A.bg i j = 0) (p) :
    h.q x t (A.plusBg (.single i j p)) 0 =
      ((h.c x t A).out (front x A)).map
        ((h.c x t A).sec ((A.leafEdges x).profile G) ⊓
         (h.c x t A).edge (.inr i) (.inr j) (p.profile G)) := by
  let B := A.plusBg (.single i j p)
  have c : (h.c x t B : h.L.Cloth (A.Leaf x.n)) = h.c x t A := by
    ext k <;> rcases k with (⟨(_|_),_⟩|_) <;> rfl
  have f : (front x B : A.Leaf x.n → Portion) = front x A := by
    funext k; rcases k with _|_ <;> rfl
  have w : (B.waves x : Edges (A.Leaf x.n) _) = A.waves x := by
    apply Edges.ext
    rintro (⟨(_|_),_⟩|_) (⟨(_|_),_⟩|_) <;> rfl
  change h.q x t B 0 = _
  rw [h.q_map, h.asked_zero, f, c]
  congr 1
  apply cut_edge _ (fun e => n (Sum.inr.inj e))
  · simp [Atom.leafEdges, z, Atom.waves]
  · simp [Atom.leafEdges, B, Atom.plusBg, z, n, Atom.waves]
  · rw [Atom.leafEdges, Atom.leafEdges, w]
    rintro (_|k) (_|l) h₁ h₂
    · rfl
    · rfl
    · rfl
    · have a : ¬ (k = i ∧ l = j) := by simpa using h₁
      have b : ¬ (k = j ∧ l = i) := by simpa using h₂
      simp [B, Atom.plusBg, Edges.single_apply, n, a, b]

variable {i j : A.K}

lemma width_passive (p : (A.ind i).Passive) :
    (h.c x t A).width (.inr i) = (A.ind i).b :=
  congrFun (rate.indWidth_passive p.ask) x

lemma pass_wide (p : (A.ind i).Passive) :
    (h.c x t A).width (.inr i) ≤ (front x A (.inr i)).size := by
  rw [h.width_passive x t A p, front, p.length, size_initial (A.ind i).nonneg]

private lemma slot_passive (p : (A.ind i).Passive) :
    (h.c x t A).slot (.inr i) = h.L.tape (ochre (A.ink i)) (A.ind i).b := by
  rw [Cloth.slot, h.width_passive x t A p]
  rfl

private noncomputable def remaining (i j : A.K) :=
  ((h.c x t A).erase₂ (.inr i) (.inr j)).canopy (front x A ∘ Subtype.val)

private lemma q_passive (n : i ≠ j) (s : (A.ind i).Passive) (d : (A.ind j).Passive)
    (z : A.bg i j = 0) (p) :
    h.q x t (A.plusBg (.single i j p)) 0 =
      h.q x t A 0 ⊓
        W.νη.cut ((h.kit x).passive (A.ink i) (A.ink j) (A.ind i).b (A.ind j).b p) *
          (W.νη.ob (h.remaining x t A i j)).full := by
  let c := h.c x t A
  let v : A.Leaf x.n := .inr i
  let w : A.Leaf x.n := .inr j
  have m : v ≠ w := fun e => n (Sum.inr.inj e)
  let r := c.erase₂ v w
  let e := Function.Embedding.subtype (fun k => k ≠ v ∧ k ≠ w)
  let f := r.out (front x A ∘ e)
  let ok := (stem x A).codRestrict {k | k ≠ v ∧ k ≠ w}
    (fun _ => ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩)
  have L : f.dropLen (r.sec (((A.leafEdges x).profile G).submatrix e)) = 0 :=
    r.loss_zero (front x A ∘ e) ((A.leafEdges x).submatrix e) h.short ((h.covers x t A).pull e ok (fun _ => rfl))
  rewrite [h.q_plus x t A i j n z, h.q_map, h.asked_zero,
    c.out_pair _ m,
    germ_wide _ _ (h.pass_wide x t A s), germ_wide _ _ (h.pass_wide x t A d),
    ← Ob.id_mul, Cloth.edge, h.passive_cut, ← h.slot_passive x t A s,
    ← h.slot_passive x t A d]
  have sf : r.full = f.src.full := congrArg _ (r.out_on ..).src.symm
  have tf : W.νη.ob (h.remaining x t A i j) = f.tgt := (r.out_on ..).tgt.symm
  rw [sf, tf]
  apply cyl_map _ _ L (sec_pair c m _)
  · exact c.diag_le ..
  · rw [← sf]; exact r.sec_le _

lemma atom_passive (n : i ≠ j) (s : (A.ind i).Passive) (d : (A.ind j).Passive)
    (z : A.bg i j = 0) (p) :
    (h.kit x).atom t (A.plusBg (.single i j p)) =
      (h.kit x).atom t A ⊓ ((h.kit x).anc t).full * (h.kit x).passivePanel A i j p := by
  let k := h.kit x
  let Y (i : A.K) := k.full (A.ind i) (A.ink i)
  let U := k.passive (A.ink i) (A.ink j) (A.ind i).b (A.ind j).b p
  have u : U ≤ (Y i * Y j).full := by
    unfold Y
    rw [← k.passiveWindow_eq s, ← k.passiveWindow_eq d, Ob.full_mul]
    exact (h.passive_grille ..).le
  apply h.eq_atom
  · exact inf_le_left.trans (h.atom_le x t A)
  rw [W.νη.cut_infT (h.atom_le x t A), h.atom, h.q_passive x t A n s d z]
  · let Z := k.trayOn A (Finset.univ.filter fun m => m ≠ i ∧ m ≠ j)
    let P := k.plate A.spr A.tint
    have a : (Y i * Y j).Apart (k.anc t) := by unfold Y; kit_apart
    have b : (Y i * Y j).Apart P := by unfold Y P; kit_apart
    have e : h.remaining x t A i j = k.anc t * (P * Z) := by
      unfold remaining Z P
      apply h.canopy_pull
      all_goals simp
    rw [← W.νη.cut_fullT, ← W.νη.cut_mul, e, Ob.full_mul, Ob.full_mul]
    rw [(a.commute_cut u le_rfl).left_comm, (b.commute_cut u le_rfl).left_comm]
    rfl
  · rw [Kit.board, Kit.panel, k.tray_two A n]
    exact Cut.mul_le_full le_rfl (Cut.mul_le_full le_rfl (Cut.mul_le_full u le_rfl))

lemma atomLaw : (h.kit x).AtomLaw where
  atom_le := h.atom_le x
  atom_free := fun t _ => h.atom_free x t
  atom_emb := fun u _ he => h.atom_emb x u _ he
  atom_iso := fun t u _ g he => h.atom_iso x t u _ g he
  atom_split := fun u _ _ s he he' => h.atom_split x u _ _ s he he'
  passive_grille := h.passive_grille x
  atom_passive := h.atom_passive x

lemma stable (y : NW) (k b) : (h.kit x).passiveWindow k b = (h.kit y).passiveWindow k b := by
  rw [h.passive_window, h.passive_window]

end OAI.NumberTheory.BSD.RADCOM.C10.Hut
