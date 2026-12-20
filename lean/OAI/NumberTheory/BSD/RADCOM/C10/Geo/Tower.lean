module
public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Word
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Half
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Seeds

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10.Geo.Seed

open Function
open scoped Quaternion Classical

variable {Ω : Samples} {D C : Type} {a : D → C}
variable {G H K : Geo Ω a}

structure Fits (G : Geo Ω a) (i : G.I) (x : Label) : Prop where
  pin : (x.pin ↔ i ∈ Set.range G.pos)
  coeff : ∀ d, G.c i = a d → x.coeff = G.B i d

structure Pair (G : Geo Ω a) (i j : G.I) (x y : Label) : Prop where
  sep : x = y → i = j
  gram : x.pair y = G.margin i j

structure Book (G : Geo Ω a) where
  tag : G.I → Label
  fits : ∀ i, Fits G i (tag i)
  pair : ∀ i j, G.c i = G.c j → Pair G i j (tag i) (tag j)

def Pres (L : Book G) (M : Book H) (e : Ext G H) : Prop :=
  ∀ i, M.tag (e.pe.anc i) = L.tag i

theorem color (e : Ext G H) (i : G.I) : H.c (e.pe.anc i) = G.c i :=
  congrFun e.color i

/-! ## Continuing along an extension -/

structure Page (G : Geo Ω a) (s : Finset G.I) (l : G.I → Label) : Prop where
  fits : ∀ i ∈ s, Fits G i (l i)
  pair : ∀ i ∈ s, ∀ j ∈ s, G.c i = G.c j → Pair G i j (l i) (l j)

theorem finish (ha : Injective a) {s : Finset G.I} {l : G.I → Label}
    (h : Page G s l) : ∃ L : Book G, ∀ i ∈ s, L.tag i = l i := by
  induction s using (show WellFounded ((· > ·) : Finset G.I → _ → Prop) from
    wellFounded_gt).induction generalizing l with | _ s ih =>
  by_cases hs : s = Finset.univ
  · subst s
    exact ⟨⟨l, fun i => h.fits i (Finset.mem_univ _),
      fun i j => h.pair i (Finset.mem_univ _) j (Finset.mem_univ _)⟩, fun _ _ => rfl⟩
  · obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by simpa [Finset.eq_univ_iff_forall] using hs
    obtain ⟨b,hb⟩ : ∃ b, ∀ d, G.c i = a d → b = G.B i d := by
      by_cases p : ∃ d, G.c i = a d
      · obtain ⟨d,hd⟩ := p
        exact ⟨_, fun d' hd' => congrArg _ (ha (hd.symm.trans hd'))⟩
      · exact ⟨0, fun d hd => (p ⟨d,hd⟩).elim⟩
    obtain ⟨x,xc,xp,xg,xj⟩ := Label.interpolate G.margin G.margin_pos
      {j | j ∈ s ∧ G.c i = G.c j} l
      (fun j hj k hk => (h.pair j hj.1 k hk.1 (hj.2.symm.trans hk.2)).gram)
      i (fun h => hi h.1) b (decide (i ∈ Set.range G.pos))
    let m := update l i x
    have mi : m i = x := update_self ..
    have mj (j) (hj : j ∈ s) : m j = l j := update_of_ne (by rintro rfl; contradiction) ..
    have page : Page G (insert i s) m := by
      constructor
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · rw [mi]
          exact ⟨by simp [xp], by rw [xc]; exact hb⟩
        rw [mj _ hj]
        exact h.fits _ hj
      · intro j hj k hk he
        simp only [Finset.mem_insert] at hj hk
        rcases hj with rfl|hj <;> rcases hk with rfl|hk
        · rw [mi]; exact ⟨fun _ => rfl,xg⟩
        · obtain ⟨ne,_,g⟩ := xj k ⟨hk,he⟩
          rw [mi, mj _ hk]; exact ⟨fun w => (ne w).elim,g⟩
        · obtain ⟨ne,g,_⟩ := xj j ⟨hj,he.symm⟩
          rw [mj _ hj, mi]; exact ⟨fun w => (ne w.symm).elim,g⟩
        · rw [mj _ hj, mj _ hk]; exact h.pair _ hj _ hk he
    obtain ⟨L,hL⟩ := ih _ (Finset.ssubset_insert hi) page
    exact ⟨L, fun j hj => (hL j (Finset.mem_insert_of_mem hj)).trans (mj _ hj)⟩

theorem book_exists (G : Geo Ω a) (ha : Injective a) : Nonempty (Book G) := by
  obtain ⟨L,_⟩ := finish ha (show Page G ∅ default from ⟨by simp, by simp⟩)
  exact ⟨L⟩

theorem onward (L : Book G) (ha : Injective a) (e : Ext G H) :
    ∃ M : Book H, Pres L M e := by
  let s := Finset.univ.image (e.pe.anc : G.I → H.I)
  let m := Function.extend e.pe.anc L.tag default
  have ml (i) : m (e.pe.anc i) = L.tag i := e.pe.anc.injective.extend_apply ..
  have page : Page H s m := by
    constructor
    · intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      rw [ml]
      refine ⟨(L.fits i).pin.trans (e.marked i).symm, fun d h => ?_⟩
      rw [color] at h
      rw [(L.fits i).coeff d h, ← e.B_eq, QMat.select_mul_apply]
    · intro _ hi _ hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
      rw [color, color, ml, ml]
      intro hc
      refine ⟨fun h => congrArg _ ((L.pair i j hc).sep h), ?_⟩
      rw [(L.pair i j hc).gram, ← e.margin_eq, HMat.select_apply]
  obtain ⟨M,hM⟩ := finish ha page
  exact ⟨M, fun i => (hM _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans (ml i)⟩

/-! ## Embeddings over a common root -/

theorem Pres.refl (L : Book G) : Pres L L (.refl G) := fun _ => rfl

variable {L : Book G} {M : Book H} {N : Book K}

theorem Pres.trans {e : Ext G H} {f : Ext H K}
    (he : Pres L M e) (hf : Pres M N f) : Pres L N (e.trans f) :=
  fun i => (hf _).trans (he i)

theorem Pres.unique {e f : Ext G H} (he : Pres L M e) (hf : Pres L M f) : e = f := by
  apply Ext.ext_anc
  ext i
  exact (M.pair _ _ ((color e i).trans (color f i).symm)).sep
    ((he i).trans (hf i).symm)

theorem mkPres (L : Book G) (M : Book H)
    (u : G.I → H.I)
    (c : ∀ i, H.c (u i) = G.c i)
    (t : ∀ i, M.tag (u i) = L.tag i)
    (n : ∀ ω, H.noise ω = (G.noise ω).pull (QMat.select u)) :
    ∃ e : Ext G H, Pres L M e := by
  have inj : Injective u := by
    intro i j h
    exact (L.pair i j (by rw [← c, ← c j, h])).sep (by rw [← t, ← t j, h])
  have mark (i) : u i ∈ Set.range H.pos ↔ i ∈ Set.range G.pos := by
    rw [← (M.fits _).pin, t, (L.fits _).pin]
  have margin : H.margin.select u = G.margin := by
    refine HMat.ext_apply fun i j => ?_
    rw [HMat.select_apply]
    by_cases hc : G.c i = G.c j
    · rw [← (M.pair (u i) (u j) (by rw [c,c,hc])).gram, t, t, (L.pair i j hc).gram]
    · apply Eq.trans (b := 0)
      · by_contra w; exact hc (by simpa only [c] using H.margin_color.color w)
      · symm; by_contra w; exact hc (G.margin_color.color w)
  have b : QMat.select u * H.B = G.B := by
    refine QMat.ext fun i j => ?_
    rw [QMat.select_mul_apply]
    by_cases hc : G.c i = a j
    · rw [← (M.fits _).coeff j ((c i).trans hc), t, (L.fits i).coeff j hc]
    · apply Eq.trans (b := 0)
      · by_contra w; exact hc ((c i).symm.trans (H.B_color.color w))
      · symm; by_contra w; exact hc (G.B_color.color w)
  obtain ⟨e, he⟩ := exists_ext (G := G) (H := H)
    ⟨u,inj⟩ mark (funext c) margin b n
  exact ⟨e, fun i => by rw [he]; exact t i⟩

theorem bridge {e : Ext G H} {f : Ext G K}
    (he : Pres L M e) (hf : Pres L N f)
    (h : ∀ i, ∃ j, K.c j = H.c i ∧ N.tag j = M.tag i) :
    ∃ g : Ext H K, Pres M N g := by
  choose u c t using h
  have eq (i) : u (e.pe.anc i) = f.pe.anc i := by
    refine (N.pair _ _ ?_).sep ?_
    · rw [c, color, color]
    · rw [t, he, hf]
  apply mkPres M N u c t
  intro ω
  rw [e.noise_eq, f.noise_eq, ← HMat.pull_mul, QMat.select_mul,
    show u ∘ e.pe.anc = f.pe.anc from funext eq]

/-! ## Books for words -/

def Book.word {g : SiteGeo Ω} (L : Book g) [Fintype D] [Fintype C] (a : D ↪ C) :
    Book (g.word a) where
  tag i := L.tag i.2
  fits i := by
    refine ⟨(L.fits i.2).pin.trans (word_marked g a i).symm, fun d h => ?_⟩
    change i.1 = a d at h
    rw [word_B_apply, ite_eq_left h]
    exact (L.fits _).coeff () rfl
  pair i j e := by
    have p := L.pair i.2 j.2 rfl
    refine ⟨fun h => Prod.ext e (p.sep h), ?_⟩
    change i.1 = j.1 at e
    rw [word_margin, HMat.mat_blockDiag, QMat.blockDiag_apply, ite_eq_left e]
    exact p.gram

theorem Pres.word {g g' : SiteGeo Ω} {L : Book g} {M : Book g'} {e : Ext g g'}
    (h : Pres L M e) [Fintype D] [Fintype C] (a : D ↪ C) :
    Pres (L.word a) (M.word a) (e.word a) :=
  fun i => h i.2

/-! ## Single-site realization -/

variable {g : SiteGeo Ω}

theorem realize (L : Book g) (s : Set Label) (hs : s.Finite) (h : Set.range L.tag ⊆ s) :
    ∃ (g' : SiteGeo Ω) (M : Book g'), Set.range M.tag = s ∧ ∃ e : Ext g g', Pres L M e := by
  let : Fintype s := hs.fintype
  let t : s → Label := Subtype.val
  let p : {i : s // (t i).pin} ↪ s := Embedding.subtype _
  let P := Pins.half p
  let u : g.I → s := fun i => ⟨L.tag i,h ⟨i,rfl⟩⟩
  let X := Label.gram t + P.floor
  have legal : P.Legal X := by
    apply ((Pins.half_half p).legal_iff X).mpr
    change (X - P.floor).PosDef
    rw [show X = _ + P.floor from rfl, add_sub_cancel_right]
    exact Label.gram_pos Subtype.val_injective
  let g' : SiteGeo Ω := {
    I := s
    P := P
    pos := p
    pins := rfl
    c := fun _ => ()
    B := QMat.ofMatrix (Matrix.of fun i _ => (t i).coeff)
    X := X
    X_color := ⟨fun _ _ _ => rfl,fun _ _ => trivial⟩
    B_color := ⟨fun _ _ _ => rfl,fun _ _ => trivial⟩
    noise := fun ω => (g.noise ω).pull (QMat.select u)
    noise_nonneg := fun ω => HMat.pull_nonneg (g.noise_nonneg ω) _
    noise_cont := HMat.continuous_iff_apply.mp ((HMat.pullL _).continuous.comp
      (HMat.continuous_iff_apply.mpr g.noise_cont))
    legal := legal
  }
  have margin : g'.margin = Label.gram (I := s) t := by
    rw [Geo.margin, floor_eq]
    exact add_sub_cancel_right _ P.floor
  let M : Book g' := {
    tag := t
    fits := fun i => by
      refine ⟨⟨fun pin => ⟨⟨i,pin⟩,rfl⟩, ?_⟩, fun _ _ => rfl⟩
      rintro ⟨j,rfl⟩
      exact j.property
    pair := fun i j _ => by
      refine ⟨fun h => Subtype.ext h, ?_⟩
      rw [margin]; exact (Label.gram_apply t i j).symm
  }
  exact ⟨g', M, Subtype.range_val, mkPres L M u (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩

/-! ## Directed towers -/

theorem towers (g : SiteGeo Ω) : ∃ T : Tower Ω, T.site ⊥ = g := by
  obtain ⟨L⟩ := book_exists g injective_id
  let sets (i : Tower.Idx) := Set.range L.tag ∪ Label.code ⁻¹' (i : Set ℝ)
  have point (i : Tower.Idx) : ∃ (g' : SiteGeo Ω) (M : Book g') (e : Ext g g'),
      (i = ⊥ → g' = g) ∧ Set.range M.tag = sets i ∧ Pres L M e := by
    by_cases h : i = ⊥
    · subst i
      exact ⟨g,L,.refl g,fun _ => rfl,by simp [sets],Pres.refl L⟩
    have fin : (sets i).Finite := (Set.finite_range _).union
      (i.finite_toSet.preimage Label.code.injective.injOn)
    obtain ⟨g',M,hM,e,pe⟩ := realize L _ fin Set.subset_union_left
    exact ⟨g',M,e,fun w => (h w).elim,hM,pe⟩
  choose site M base root range good using point
  have link (i j) (h : i ≤ j) : ∃ e, Pres (M i) (M j) e := by
    have sub : Set.range (M i).tag ⊆ Set.range (M j).tag := by
      rw [range, range]
      exact Set.union_subset_union (Set.Subset.refl _) (Set.preimage_mono h)
    apply bridge (good i) (good j)
    intro x
    obtain ⟨y,hy⟩ := sub (Set.mem_range_self x)
    exact ⟨y,rfl,hy⟩
  choose ext ok using link
  refine ⟨{
    site := site
    ext := fun h => ext _ _ h
    ext_refl := fun i => (ok i i le_rfl).unique (Pres.refl _)
    ext_trans := fun h h' => ((ok _ _ h).trans (ok _ _ h')).unique (ok _ _ (h.trans h'))
    absorb := ?_
  }, root _ rfl⟩
  intro D C _ _ a i G e
  obtain ⟨N,pe⟩ := onward ((M i).word a) a.injective e
  let j := i ∪ Finset.univ.image (fun x => Label.code (N.tag x))
  have hij : i ≤ j := Finset.subset_union_left
  have pj := (ok i j hij).word a
  have incl (x) : ∃ y, ((site j).word a).c y = G.c x ∧
      ((M j).word a).tag y = N.tag x := by
    have t : N.tag x ∈ Set.range (M j).tag := by
      rw [range]
      exact Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    obtain ⟨z,hz⟩ := t
    exact ⟨(G.c x,z),rfl,hz⟩
  obtain ⟨f,pf⟩ := bridge pe pj incl
  exact ⟨j,hij,f,(pe.trans pf).unique pj⟩

public theorem hasTowers : HasTowers := ⟨towers⟩

end OAI.NumberTheory.BSD.RADCOM.C10.Geo.Seed
