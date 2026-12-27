module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Output

/-!
# Constructing simultaneous simulators

From the arithmetic matrix-action hypothesis one gets an action on the
product of all axes and a probe; inflate along this product.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

open P2 P2.H BoardMat Filter
open BSD.H (Mat.World Mat.Action Mat.Box Mat.Rate Mat.Budget Mat.Allowed Mat.Effective)

noncomputable section
universe u

variable {A : Arith.{u}} [Shifts A] {K : Level} {X : Axis}

namespace Factory

/-- An axis can have empty initial terms; fit it eventually to a
nowhere-empty matrix rate. -/
def FitsRate (X : Axis) (r : Mat.Rate) : Prop :=
  ∀ᶠ n in atTop, Nonempty (Fin (r.dim n) ≃ X.idx n)

lemma exists_rate (X : Axis) : ∃ r, FitsRate X r := by
  obtain ⟨C,d,h⟩ := X.poly
  let D n := min (max 1 (Fintype.card (X.idx n))) ((C+1)*(n+1)^d)
  refine ⟨⟨D,fun _ => by dsimp [D]; positivity,C+1,d,fun _ => min_le_right ..⟩,?_⟩
  filter_upwards [X.live,h] with n hl h
  have : D n = Fintype.card (X.idx n) := by
    unfold D
    rw [max_eq_right (Fintype.card_pos), min_eq_left]
    exact h.trans (by gcongr; omega)
  exact ⟨(Fintype.equivFinOfCardEq this.symm).symm⟩

def reencode {ι ν : Type} [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    (e : ν ≃ ι) : Matrix ι ι K →+* Matrix ν ν Qbar :=
  K.toIntermediateField.val.toRingHom.mapMatrix.comp
    (Matrix.reindexRingEquiv K e.symm).toRingHom

open Classical in
def encode (r : Mat.Rate) (B : BoardMat X K) : Mat.Box r :=
  fun n => if h : Nonempty (Fin (r.dim n) ≃ X.idx n) then reencode h.some (B n) else 0

variable {r : Mat.Rate} {B : BoardMat X K}

lemma encode_spec (hr : FitsRate X r) :
    ∀ᶠ n in atTop, ∃ e : Fin (r.dim n) ≃ X.idx n, ∀ B : BoardMat X K,
      encode r B n = reencode e (B n) := by
  filter_upwards [hr] with n h
  exact ⟨h.some, fun _ => _root_.dite_eq_left h⟩

lemma budget (hr : FitsRate X r) {b} (h : Bound B b) :
    Mat.Budget K b.pin (encode r B) := by
  classical
  intro σ
  have both := (h.and (encode_spec (K := K) hr)).filter_mono σ.cofinal
  constructor
  · filter_upwards [both] with n ⟨_,e,k⟩ ⟨i,j⟩
    rw [k]
    exact (B n (e i) (e j)).property
  · intro v ε hε
    filter_upwards [both] with n ⟨h,e,k⟩ ⟨i,j⟩
    rw [k, Tariff.pin_inl]
    apply le_trans _ (σ.scale.rad_mono n (le_add_of_nonneg_right hε.le))
    change v.abs ↑(B n (e i) (e j)) ≤ _
    rw [v.abs_coe]
    exact h _ _ _
  · refine ⟨b.support.image (Place.below ℚ), ?_⟩
    filter_upwards [both] with n ⟨h,e,k⟩ ⟨i,j⟩ v hv
    have bv : b (v.res K) = 0 := by
      by_contra hn
      exact hv (Finset.mem_image.mpr ⟨_, Finsupp.mem_support_iff.mpr hn, v.below K⟩)
    rw [k]
    change v.abs ↑(B n (e i) (e j)) ≤ _
    rw [v.abs_coe]
    apply (h _ _ _).trans
    simp [bv]

lemma allowed (hr : FitsRate X r) (h : Moderate B) : Mat.Allowed K (encode r B) :=
  let ⟨b,bh⟩ := h
  ⟨_, ⟨b.isPin,b.atLevel⟩, budget hr bh⟩

variable (g : Mat.Action A.depth K r)

lemma carries (hr : FitsRate X r) {b c : Tariff K}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : Bound B (b-c)) :
    Carries (b.depth A) (c.depth A) (g.act (encode r B)) :=
  g.carries ⟨⟨b.isPin,b.atLevel⟩,Tariff.pin_nonneg hb⟩
    ⟨⟨c.isPin,c.atLevel⟩,Tariff.pin_nonneg hc⟩
    (by simpa using budget hr h)

lemma exists_eval (hr : FitsRate X r) (B : BoardMat X K) :
    ∃ f : RHom g.obj g.obj, Moderate B → f.gen = g.act (encode r B) := by
  by_cases h : Moderate B
  · obtain ⟨b,h⟩ := h
    exact ⟨RHom.ofCarries (carries (B := B) g hr
      (le_sup_right (a := b)) le_rfl (by simpa using h.weaken le_sup_left)),fun _ => rfl⟩
  · exact ⟨0, fun k => (h k).elim⟩

lemma simulate (hr : FitsRate X r) : Nonempty (Simulator K X g.obj) := by
  choose f hf using exists_eval g hr
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply RHom.ext
    rw [hf _ .one, RHom.gen_one, ← g.one]
    refine g.congr (allowed hr .one) ?_
    filter_upwards [encode_spec (K := K) hr] with n ⟨e,k⟩
    simp [k]
  · apply RHom.ext
    rw [hf _ .zero, RHom.gen_zero, ← g.zero]
    refine g.congr (allowed hr .zero) ?_
    filter_upwards [encode_spec (K := K) hr] with n ⟨e,k⟩
    simp [k]
  · intro M N h k
    apply RHom.ext
    rw [RHom.gen_add, hf _ h, hf _ k, hf _ (h.add k), ← g.add (allowed hr h) (allowed hr k)]
    refine g.congr (allowed hr (h.add k)) ?_
    filter_upwards [encode_spec (K := K) hr] with n ⟨e,l⟩
    simp [l]
  · intro M N h k
    apply RHom.ext
    rw [RHom.gen_mul, hf _ h, hf _ k, hf _ (h.mul k), ← g.mul (allowed hr h) (allowed hr k)]
    refine g.congr (allowed hr (h.mul k)) ?_
    filter_upwards [encode_spec (K := K) hr] with n ⟨e,l⟩
    simp [l]
  · intro M N h h'
    apply RHom.ext
    rw [hf _ h, hf _ (h.congr h')]
    refine g.congr (allowed hr h) ?_
    filter_upwards [encode_spec (K := K) hr, h'] with n ⟨e,l⟩ hn
    rw [l,l,hn]
  · intro b c B hb hc h
    rw [hf _ h.moderate]
    exact carries g hr hb hc h

lemma any_axis (w : Mat.World A) (K : Level) (X : Axis) :
    ∃ M : A.C, Neutral M ∧ mass M = 1 ∧ Nonempty (Simulator K X M) := by
  obtain ⟨r,hr⟩ := exists_rate X
  obtain ⟨g⟩ := w K r
  exact ⟨_,g.neutral,g.rank,simulate g hr⟩

end Factory


namespace Orchestra

def reindex {Y : Axis} (e : ∀ n, X.idx n ≃ Y.idx n) :
    BoardMat Y K →+* BoardMat X K where
  toFun B n := Matrix.reindexRingEquiv K (e n).symm (B n)
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma reindex_apply {Y : Axis} (e : ∀ n, X.idx n ≃ Y.idx n)
    (B : BoardMat Y K) (n) (i j) : reindex e B n i j = B n (e n i) (e n j) := rfl

variable {J : Type} [Fintype J] [DecidableEq J] (xs : J → Axis)

abbrev rack : Axis where
  idx n := ∀ j, (xs j).idx n
  live := by
    filter_upwards [eventually_all.mpr fun j => (xs j).live] with n h
    exact ⟨fun j => (h j).some⟩
  poly := by
    choose C d h using fun j => (xs j).poly
    refine ⟨∏ j, C j, ∑ j, d j, ?_⟩
    filter_upwards [eventually_all.mpr h] with n h
    rw [Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact _root_.Finset.prod_le_prod fun j _ => h j

abbrev back (j : J) := rack (fun k : {k : J // k ≠ j} => xs k)

abbrev cutAt (j : J) (n) :
    (rack xs).lab.idx n ≃ ((xs j).lab.prod (back xs j)).idx n :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt j _)).trans (Equiv.prodAssoc ..).symm

def feed (j : J) : Expansion (xs j).lab (rack xs).lab K where
  lift := (reindex (cutAt xs j)).comp (expandL (back xs j)).lift
  entry B n i l := (expandL (back xs j)).entry B n (cutAt xs j n i) (cutAt xs j n l)

lemma feed_eq (j : J) (B : BoardMat (xs j).lab K) :
    (feed xs j).lift B = reindex (cutAt xs j) (B.sideL (back xs j)) := rfl

lemma feed_apply (j : J) (B : BoardMat (xs j).lab K) (n) (i l) :
    (feed xs j).lift B n i l =
      if (∀ k, k ≠ j → i.2 k = l.2 k) then B n (i.1,i.2 j) (l.1,l.2 j) else 0 := by
  rw [feed_eq,reindex_apply,sideL_apply]
  have e : (cutAt xs j n i).2 = (cutAt xs j n l).2 ↔ _ :=
    show _ ↔ ∀ k, k ≠ j → i.2 k = l.2 k from
      ⟨fun h k hk => congrFun h ⟨k,hk⟩, fun h => funext fun k => h _ k.2⟩
  exact if_congr e rfl rfl

lemma feed_pilot (j : J) (B : BoardMat probe K) :
    (feed xs j).lift (B.sideL _) = B.sideL (rack xs) := by
  funext n
  ext i l : 1
  rw [feed_apply, sideL_apply, sideL_apply]
  by_cases h : i.2 = l.2
  · simp [h]
  rw [_root_.ite_eq_right h]
  split
  · rename_i e
    rw [_root_.ite_eq_right]
    intro f
    refine h (funext fun k => ?_)
    by_cases hk : k = j
    · subst k; exact f
    · exact e k hk
  · rfl

lemma feed_static {j k : J} (h : j ≠ k) (C : BoardMat (xs k) K) :
    ∃ D : BoardMat (back xs j) K, (feed xs k).lift C.onProbe =
      reindex (cutAt xs j) (D.sideR (xs j).lab) := by
  let k' : {k : J // k ≠ j} := ⟨k,h.symm⟩
  let D : BoardMat (back xs j) K := fun n => Matrix.of fun p q =>
    if (∀ m, m.val ≠ k → p m = q m) then C n (p k') (q k') else 0
  refine ⟨D, ?_⟩
  funext n
  ext i l : 1
  rw [feed_apply, onProbe_apply, reindex_apply, sideR_apply]
  unfold D
  rw [Matrix.of_apply, ← ite_and, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨e,f⟩
    exact ⟨Prod.ext f (e _ h),fun m => e m.1⟩
  · rintro ⟨e,f⟩
    have := congrArg Prod.fst e
    refine ⟨fun m hm => ?_, this⟩
    by_cases hj : m = j
    · subst m; exact congrArg Prod.snd e
    · exact f ⟨m,hj⟩ hm

lemma feed_commute {j k : J} (h : j ≠ k) (B : BoardMat (xs j).lab K)
    (C : BoardMat (xs k) K) :
    Commute ((feed xs j).lift B) ((feed xs k).lift C.onProbe) := by
  obtain ⟨D,he⟩ := feed_static xs h C
  rw [he, feed_eq]
  exact (commute_side B D).map _

end Orchestra

open Orchestra

/-- Simulators with a common probe, in a matrix world. -/
public theorem exists_festival (w : Mat.World A) (K : Level)
    {J : Type} [Finite J] (xs : J → Axis) : Nonempty (Festival A K xs) := by
  classical
  let := Fintype.ofFinite J
  obtain ⟨M, hM, h₁, ⟨s⟩⟩ := Factory.any_axis w K (rack xs).lab
  exact ⟨{
    M := M
    mass_one := h₁
    pilot := s.restrict (expandL _)
    sim j := s.restrict (feed xs j)
    align j {_} _ := congrArg s.eval (feed_pilot xs j _)
    cross {j k} h {B C} hb hc :=
      s.commute ((feed xs j).moderate hb) ((feed xs k).moderate hc.onProbe)
        (feed_commute xs h _ _)
  }⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
