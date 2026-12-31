module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Reduce
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Easel
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Simplex model on a fixed Laurent sector

A marking by vertices with a spare axis.
Rectangular and clique coefficients. Calculation of
omission pieces using common tails; at critical widths
forgetful projections are quasi-isomorphisms; at general
widths the low-degree cohomology is unchanged by lowering
widths.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Function Finset DC
open scoped Classical

/-- Marking for a Laurent Radial system. -/
structure Board {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] (D : Radial E X ι)
    (J : Finset ℕ) where
  mark : ℕ → ι
  inj : Set.InjOn mark J
  spare : ∃ k : ι, ∀ i ∈ J, mark i ≠ k
  b : ι → ℝ
  pos : ∀ k, 0 < b k
  broad : D.Broad

namespace Board

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι}
  {J : Finset ℕ} (B : Board D J)
  {I V s t : Finset ℕ} {i j k : ℕ} {d : ℤ} {w v : ι → ℝ}

/-- Marked axes. -/
def axes (s : Finset ℕ) := s.image B.mark

theorem mem_axes {k} : k ∈ B.axes s ↔ ∃ i ∈ s, B.mark i = k := mem_image

theorem marked (hi : i ∈ s) : B.mark i ∈ B.axes s := B.mem_axes.mpr ⟨i,hi,rfl⟩

theorem axes_mono : Monotone B.axes := fun _ _ h => image_subset_image h

theorem unmarked (hs : s ⊆ J) (hi : i ∈ J) (no : i ∉ s) : B.mark i ∉ B.axes s := by
  rintro h
  obtain ⟨j,hj,e⟩ := B.mem_axes.mp h
  exact no (B.inj (hs hj) hi e ▸ hj)

@[simp] theorem axes_singleton (i) : B.axes {i} = {B.mark i} := image_singleton ..

theorem axes_insert [DecidableEq ι] (i s) :
    B.axes (insert i s) = insert (B.mark i) (B.axes s) := by
  ext k; simp [B.mem_axes,eq_comm]

/-- Spectator constraints at a face, and the basic gate of a vertex. -/
abbrev seat (s) := bed B.b (B.axes s)

abbrev gate (i) := base B.b (B.mark i)

theorem seat_mono (a : s ⊆ t) : B.seat s ⊆ B.seat t := bed_mono (B.axes_mono a)

theorem seat_gate (hs : s ⊆ J) (hi : i ∈ J) (no : i ∉ s) : B.seat s ⊆ B.gate i :=
  fun _ hp => hp _ (B.unmarked hs hi no)

theorem seat_insert (hs : s ⊆ J) (hi : i ∈ J) (no : i ∉ s) :
    B.seat (insert i s) ∩ B.gate i = B.seat s := by
  rw [seat,B.axes_insert]
  exact bed_insert (B.unmarked hs hi no)

/-! ## Rectangular coefficients -/

/-- Subspaces, inclusions, no quotient. -/
@[instance_reducible]
def plain (z : Set (ι → ℝ)) : Easel E.R J where
  obj s _ := Ob.of _ (D.part (z ∩ B.seat s))
  arr a _ _ := Submodule.inclusion (D.part_mono (Set.inter_subset_inter_right _ (B.seat_mono a)))
  self _ _ := rfl
  paste _ _ _ _ _ _ := rfl

private def incl (z y) : (B.plain (z ∩ y)).Pipe (B.plain z) where
  app _ _ := Submodule.inclusion (D.part_mono (fun _ hp => ⟨hp.1.1,hp.2⟩))
  comm _ _ _ _ := rfl

private def cut (z y) : (B.plain z).Pipe (B.plain (z ∩ y)) where
  app _ _ := (D.cut y).restrict (by
    intro x hx
    have h := (D.mem_part.mp hx).cut y
    exact ((h.left.inter (D.on_cut ..)).inter h.right).mem)
  comm _ _ _ _ := rfl

private theorem plain_split {z y} (m : D.Mask y)
    (h : ((B.plain (z ∩ y)).cx I V).Van d)
    (hc : ((B.plain (z ∩ yᶜ)).cx I V).Van d) : ((B.plain z).cx I V).Van d := by
  refine (Short.ofSES ((B.incl z y).ses (B.cut z yᶜ) (fun s k => ?_))).van_mid d h hc
  refine ⟨fun _ _ e => by
    have h := congrArg Subtype.val e
    exact Subtype.ext h, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have hz : D.cut yᶜ x.val = 0 := congrArg Subtype.val hx
      have hy : D.On x.val y := by
        rw [m.cut_compl] at hz; exact (sub_eq_zero.mp hz).symm
      have hs := D.mem_part.mp x.prop
      exact ⟨⟨x.val,((hs.left.inter hy).inter hs.right).mem⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact Subtype.ext (D.mem_part.mp x.prop).left.right.cut_compl
  · intro x
    exact ⟨(B.incl z yᶜ).app s k.toFace x,Subtype.ext (D.mem_part.mp x.prop).left.right.eq⟩

private theorem plain_one {z} (hv : V ⊆ J)
    (hi : i ∈ V) (ni : i ∉ I) (hd : I.Nonempty ∨ d ≠ 1)
    (hz : z ⊆ B.gate i) :
    ((B.plain z).cx I V).Van d := by
  refine (B.plain z).van_axis (hv hi) hi ni hd (fun s no h _ => ?_)
  refine ⟨fun _ _ e => by
    have h := congrArg Subtype.val e
    exact Subtype.ext h, fun x => ⟨⟨x.val,?_⟩,rfl⟩⟩
  have hx := D.mem_part.mp x.prop
  have hs := hx.right.inter (hx.left.mono hz)
  rw [B.seat_insert h.sub (hv hi) no] at hs
  exact (hx.left.inter hs).mem

private theorem plain_cover {z} (hv : V ⊆ J) (hd : I.Nonempty ∨ d ≠ 1)
    {U : Finset ℕ} (hu : U ⊆ V \ I)
    (hit : ∀ s, Range J I V s → d = #s → ∀ p ∈ z ∩ B.seat s, ∃ i ∈ U, p ∈ B.gate i) :
    ((B.plain z).cx I V).Van d := by
  induction U using Finset.induction_on generalizing z with
  | empty =>
    refine (B.plain z).van_blank (fun s k ds => ⟨fun x y => ?_⟩)
    apply Subtype.ext
    have no (p) (hp : p ∈ z ∩ B.seat s) := hit s k ds p hp
    simp at no
    exact sub_eq_zero.mp (((D.mem_part.mp x.prop).sub (D.mem_part.mp y.prop)).zero
      (fun p hp => no p hp.1 hp.2))
  | @insert i U _ ih =>
    obtain ⟨hi,hu⟩ := insert_subset_iff.mp hu
    obtain ⟨iv,ni⟩ := mem_sdiff.mp hi
    refine B.plain_split (y := B.gate i) (D.mask_gate ..)
      (B.plain_one hv iv ni hd Set.inter_subset_right) (ih hu ?_)
    intro s k ds p hp
    obtain ⟨j,hj,h⟩ := hit s k ds p ⟨hp.1.1,hp.2⟩
    exact ⟨j,(mem_insert.mp hj).resolve_left (fun e => hp.1.2 (e ▸ h)),h⟩

theorem plain_van (z) (hv : V ⊆ J) (hd : I.Nonempty ∨ d ≠ 1)
    (lt : d < #V) : ((B.plain z).cx I V).Van d := by
  refine B.plain_cover hv hd le_rfl (fun s k ds p hp => ?_)
  obtain ⟨i,hi,no⟩ := exists_of_ssubset (show s ⊂ V from
    ⟨k.hi, fun h => by have := card_le_card h; omega⟩)
  exact ⟨i,mem_sdiff.mpr ⟨hi,fun h => no (k.lo h)⟩,B.seat_gate k.sub (hv hi) no hp.2⟩

theorem plain_thin (z) (lt : d < #J) : (B.plain z).Thin d :=
  fun _ hi _ => B.plain_van _ le_rfl (.inl hi) lt

end Board

section

variable {R : Type} [Ring R] {X : Type} [AddCommGroup X] [Module R X]
  {p q k l : Submodule R X}

/-- Classes of one submodule modulo another. -/
abbrev Layers (p k : Submodule R X) := p.map k.mkQ

namespace Layers

def proj (p k : Submodule R X) : p →ₗ[R] Layers p k :=
  k.mkQ.restrict (fun x hx => ⟨x,hx,rfl⟩)

theorem proj_surj (p k : Submodule R X) : Surjective (proj p k) := by
  rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩

theorem proj_eq (x y : p) : proj p k x = proj p k y ↔ (x : X) ≡ y [SMOD k] :=
  Subtype.ext_iff

theorem proj_zero (x : p) : proj p k x = 0 ↔ (x : X) ∈ k :=
  Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero _)

def jump (h : p ≤ q) (g : k ≤ l) : Layers p k →ₗ[R] Layers q l :=
  (Submodule.factor g).restrict (by
    rintro _ ⟨x,hx,rfl⟩; exact ⟨x,h hx,rfl⟩)

theorem jump_proj (h : p ≤ q) (g : k ≤ l) (x) :
    jump h g (proj p k x) = proj q l ⟨x,h x.prop⟩ := rfl

theorem jump_self (p k : Submodule R X) (x : Layers p k) : jump le_rfl le_rfl x = x := by
  obtain ⟨x,rfl⟩ := proj_surj _ _ x
  rw [jump_proj]

variable {r n : Submodule R X}

theorem jump_jump (a : p ≤ q) (b : k ≤ l) (c : q ≤ r) (d : l ≤ n) (x) :
    jump c d (jump a b x) = jump (a.trans c) (b.trans d) x := by
  obtain ⟨x,rfl⟩ := proj_surj _ _ x
  rw [jump_proj,jump_proj,jump_proj]

theorem square {q' l' : Submodule R X}
    (a : p ≤ q) (b : k ≤ l) (c : q ≤ r) (d : l ≤ n)
    (e : p ≤ q') (f : k ≤ l') (g : q' ≤ r) (h : l' ≤ n) (x) :
    jump c d (jump a b x) = jump g h (jump e f x) := by rw [jump_jump,jump_jump]

end Layers
end

namespace Board

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι}
  {J : Finset ℕ} (B : Board D J)
  {I V s t : Finset ℕ} {i j k : ℕ} {d : ℤ} {w v : ι → ℝ}

/-! ## Clique coefficients -/

abbrev row (s) := D.part (B.seat s)

abbrev kern (w) (s) := D.clique (B.axes s) w

theorem row_mono : Monotone B.row := fun _ _ h => D.part_mono (B.seat_mono h)

theorem kern_mono (a : s ⊆ t) (h : ∀ i ∈ s, v (B.mark i) ≤ w (B.mark i)) :
    B.kern w s ≤ B.kern v t :=
  D.clique_mono (B.axes_mono a) (by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := B.mem_axes.mp hk
    exact h i hi)

abbrev slot (w : ι → ℝ) (s : Finset ℕ) : Ob E.R := Ob.of _ (Layers (B.row s) (B.kern w s))

def proj (w : ι → ℝ) (s) : B.row s →ₗ[E.R] B.slot w s := Layers.proj ..

theorem surj (w s) : Surjective (B.proj w s) := Layers.proj_surj _ _

theorem proj_zero (x) : B.proj w s x = 0 ↔ x.val ∈ B.kern w s :=
  Layers.proj_zero _

theorem proj_eq (x y) : B.proj w s x = B.proj w s y ↔ x.val ≡ y.val [SMOD B.kern w s] :=
  Layers.proj_eq ..

/-- Coefficients at specified widths. -/
@[instance_reducible]
def stencil (w : ι → ℝ) : Easel E.R J where
  obj s _ := B.slot w s
  arr a _ _ := Layers.jump (B.row_mono a) (B.kern_mono a (fun _ _ => le_rfl))
  self _ _ := Layers.jump_self _ _ _
  paste a b _ _ _ x := Layers.jump_jump (B.row_mono a) (B.kern_mono a (fun _ _ => le_rfl))
    (B.row_mono b) (B.kern_mono b (fun _ _ => le_rfl)) x

theorem arr_proj (a : s ⊆ t) (h k x) :
    (B.stencil w).arr a h k (B.proj w s x) =
      B.proj w t ⟨x.val,B.row_mono a x.prop⟩ := Layers.jump_proj (B.row_mono a)
    (B.kern_mono a (fun _ _ => le_rfl)) x

/-- Lower widths. -/
def lower (h : v ≤ w) : (B.stencil w).Pipe (B.stencil v) where
  app _ _ := Layers.jump le_rfl (B.kern_mono le_rfl (fun _ _ => h _))
  comm {s t} a _ _ x := Layers.square le_rfl (B.kern_mono (s := s) le_rfl (fun _ _ => h _))
    (B.row_mono a) (B.kern_mono a (fun _ _ => le_rfl))
    (B.row_mono a) (B.kern_mono a (fun _ _ => le_rfl))
    le_rfl (B.kern_mono (s := t) le_rfl (fun _ _ => h _)) x

theorem lower_proj (h : v ≤ w) (s k x) :
    (B.lower h).app s k (B.proj w s x) = B.proj v s x :=
  Layers.jump_proj le_rfl (B.kern_mono (s := s) le_rfl (fun _ _ => h _)) x

theorem lower_surj (h : v ≤ w) (s k) : Surjective ((B.lower h).app s k) := by
  intro x
  obtain ⟨y,rfl⟩ := B.surj v s x
  exact ⟨_,B.lower_proj h s k y⟩

theorem lower_comp (h : v ≤ w) {u} (g : u ≤ v) :
    (B.lower g).comp (B.lower h) = B.lower (g.trans h) := by
  apply Easel.Pipe.ext
  funext s k
  apply LinearMap.ext; intro x
  obtain ⟨_,rfl⟩ := B.surj w s x
  simp only [Easel.Pipe.comp, LinearMap.comp_apply]
  rw [lower_proj,lower_proj,lower_proj]

/-- Lift from a common region. -/
private def lift (z w) : (B.plain z).Pipe (B.stencil w) where
  app s _ := (B.proj w s).comp (Submodule.inclusion (D.part_mono Set.inter_subset_right))
  comm a h k x := B.arr_proj a h k ⟨x.val,(D.mem_part.mp x.prop).right.mem⟩

theorem wpos (hw : B.b ≤ w) (k) : 0 < w k := (B.pos k).trans_le (hw k)

private theorem lift_inj (hw : B.b ≤ w) (a s h) :
    Injective ((B.lift (tail univ a w) w).app s h) := by
  obtain ⟨z,no⟩ := B.spare
  have nz : z ∉ B.axes s := by
    rintro hz; obtain ⟨k,hk,e⟩ := B.mem_axes.mp hz
    exact no k (h.sub hk) e
  refine (injective_iff_map_eq_zero _).mpr (fun x hx => Subtype.ext ?_)
  exact D.tail_injective B.broad (fun k _ => B.wpos hw k) nz
    ((D.mem_part.mp x.prop).left.mono (tail_anti (subset_univ _)))
    ((B.proj_zero ⟨x.val,(D.mem_part.mp x.prop).right.mem⟩).mp hx)

open Filter in
private theorem lift_cover (hw : B.b ≤ w) (hi : i ∈ s) (h)
    (x : (B.stencil w).obj s h) :
    ∀ᶠ r in atBot, ∃ y, (B.lift (tail univ (offset (B.mark i) r) w) w).app s h y = x := by
  obtain ⟨x,rfl⟩ := B.surj w s x
  refine (D.tail_lift B.broad (B.marked hi) (B.wpos hw) hw (D.mem_part.mp x.prop)).mono
    (fun r hz => ?_)
  obtain ⟨z,e,hz⟩ := hz
  exact ⟨⟨z,hz.mem⟩,(B.proj_eq ⟨z,hz.right.mem⟩ x).mpr e.symm⟩

private theorem van_lift {R : Type} [Ring R] {A C : DC R}
    (f : A ⟶d C) (inj : Injective f.f) (van : A.Van d)
    {x} (px : C.p d x = x) (dx : C.d x = 0) (h : ∃ y, f.f y = x) :
    ∃ y, C.d y = x := by
  obtain ⟨y,rfl⟩ := h
  have p : A.p d y = y := inj (by rw [← f.p_f,px])
  have c : A.d y = 0 := inj (by rw [← f.d_f,dx,map_zero])
  obtain ⟨z,rfl⟩ := (A.van_iff d).mp van y p c
  exact ⟨_,f.d_f z⟩

open Filter in
private theorem omitting (hw : B.b ≤ w) (hi : i ∈ I)
    (van : ∀ r, ((B.plain (tail univ (offset (B.mark i) r) w)).cx I V).Van d) :
    ((B.stencil w).cx I V).Van d := by
  let f (r) := B.lift (tail univ (offset (B.mark i) r) w) w
  refine (van_iff ..).mpr (fun x px dx => ?_)
  have ok : ∀ᶠ r in atBot, ∀ s ∈ J.powerset, ∀ k : Range J I V s,
      ∃ y, (f r).app s k.toFace y = (B.stencil w).get k x :=
    (eventually_all_finset _).mpr (fun _ _ => eventually_all.mpr
      (fun k => B.lift_cover hw (k.lo hi) k.toFace _))
  obtain ⟨r,hr⟩ := ok.exists
  exact van_lift ((f r).cx I V) ((f r).cx_inj (fun s k => B.lift_inj hw _ s k.toFace))
    (van r) px dx
    ((f r).cx_range x (fun s k => hr s (mem_powerset.mpr k.sub) k))

theorem thin (hw : B.b ≤ w) (lt : d < #J) : (B.stencil w).Thin d := by
  intro I hn _
  obtain ⟨i,hi⟩ := hn
  exact B.omitting hw hi (fun _ => B.plain_van _ le_rfl (.inl ⟨i,hi⟩) lt)

/-- At critical width the cohomology is unchanged when removing
vertices, so long as two remain. -/
theorem pair_quasi (ne : i ≠ j) (hi : i ∈ V) (hj : j ∈ V) (hv : V ⊆ J) :
    ((B.stencil B.b).restrict hv).Quasi := by
  refine (B.stencil B.b).restrict_quasi hv (fun U vu uj k hk kv d =>
    B.omitting le_rfl (mem_singleton_self k) (fun r =>
      B.plain_cover uj (.inl (singleton_nonempty _)) le_rfl ?_))
  intro s h ds p hp
  have sep : B.mark i ≠ B.mark j := fun e => ne (B.inj (hv hi) (hv hj) e)
  have hit (l) (hl : l ∈ V) : l ∈ U \ {k} ∧ offset (B.mark k) r (B.mark l) = 0 :=
    ⟨mem_sdiff.mpr ⟨vu hl,by simpa using ne_of_mem_of_not_mem hl kv⟩,
      offset_zero (fun e => ne_of_mem_of_not_mem hl kv (B.inj (hv hl) (uj hk) e)) r⟩
  have g := hp.1 _ (mem_univ _) _ (mem_univ _) sep
  rw [(hit _ hi).2,(hit _ hj).2] at g
  exact g.elim (fun h => ⟨i,(hit _ hi).1,h⟩) (fun h => ⟨j,(hit _ hj).1,h⟩)

/-! ## Width lowering -/

private theorem same (h : v ≤ w) (k : Face J s)
    (eq : ∀ j ∈ s, v (B.mark j) = w (B.mark j)) :
    Bijective ((B.lower h).app s k) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun x hx => ?_), B.lower_surj h s k⟩
  obtain ⟨x,rfl⟩ := B.surj w s x
  rw [B.lower_proj,B.proj_zero] at hx
  exact (B.proj_zero x).mpr (B.kern_mono le_rfl (fun j hj => (eq j hj).ge) hx)

private theorem single (h : v ≤ w) (hv : B.b ≤ v) (hi : i ∈ J)
    (eq : ∀ j ∈ J, j ≠ i → v (B.mark j) = w (B.mark j))
    (lt : d+1 < #J) :
    Bijective ((B.lower h).whole.H d) :=
  (B.lower h).whole_bij hi (B.thin (hv.trans h) (by omega)) (B.thin (hv.trans h) lt)
    (B.thin hv (by omega)) (B.thin hv lt)
    (fun _ k no => B.same h k (fun j hj => eq j (k.sub hj) (ne_of_mem_of_not_mem hj no)))

private theorem pipe_comp {R : Type} [Ring R] {X Y Z : Easel R J}
    (f : X.Pipe Y) (g : Y.Pipe Z)
    (hf : Bijective (f.whole.H d)) (hg : Bijective (g.whole.H d)) :
    Bijective ((g.comp f).whole.H d) := by
  rw [Easel.Pipe.whole,Easel.Pipe.comp_cx,Hom.comp_H]
  exact hg.comp hf

/-- The cohomology map on lowering any widths (down to at
least the critical width) is bijective through degree N-2. -/
theorem lower_bij (h : v ≤ w) (hv : B.b ≤ v)
    (lt : d+1 < #J) : Bijective ((B.lower h).whole.H d) := by
  suffices ∀ I : Finset ℕ, I ⊆ J → (∀ j ∈ J, j ∉ I → v (B.mark j) = w (B.mark j)) →
      Bijective ((B.lower h).whole.H d) from
    this J le_rfl (fun _ hj no => (no hj).elim)
  intro I
  induction I using Finset.induction_on generalizing w with
  | empty =>
    intro _ eq
    exact (B.lower h).quasi (fun _ k =>
      B.same h k.toFace (fun j hj => eq j (k.sub hj) (notMem_empty _))) d
  | @insert i I _ ih =>
    intro sub eq
    obtain ⟨hi,sub'⟩ := insert_subset_iff.mp sub
    let u k := if k = B.mark i then v k else w k
    have a : v ≤ u := fun k => by unfold u; split; exact le_rfl; exact h k
    have b : u ≤ w := fun k => by unfold u; split; exact h k; exact le_rfl
    rw [← B.lower_comp b a]
    refine pipe_comp _ _ (B.single b (hv.trans a) hi
      (fun _ hj ne => ite_eq_right (fun e => ne (B.inj hj hi e))) lt) (ih a sub' ?_)
    intro j hj no
    unfold u
    split
    · rfl
    · next hne =>
        apply eq j hj
        simpa [show j ≠ i from fun e => hne (congrArg B.mark e)] using no

end Board
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
