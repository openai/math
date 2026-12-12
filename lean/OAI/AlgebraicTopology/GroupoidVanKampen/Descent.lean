import OAI.AlgebraicTopology.GroupoidVanKampen.PathTransport

/-!
Compatible transports on an open cover glue uniquely. Subdividing paths and squares proves
independence of the local choices and homotopy invariance.
-/

/-! Here we prove existence and independence of this choice, including composition for
intervals. The square argument for homotopy invariance is separate. -/

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open Set unitInterval

variable {X Y ι G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]

/-- Gluing data for a transport defined on an open cover. -/
structure DescentData (X ι G : Type*) [TopologicalSpace X] [Group G] where
  chart : ι → Set X
  opens : ∀ i, IsOpen (chart i)
  cover : ∀ x : X, ∃ i, x ∈ chart i
  read : (i : ι) → Transport (chart i) G
  agree : ∀ i j (γ : Curve (chart i)) (δ : Curve (chart j)), (∀ t : I, (γ t : X) = δ t) →
    (read i).read γ = (read j).read δ

namespace DescentData

noncomputable section

variable (D : DescentData X ι G) {γ : Curve X}

def LiesInPatch (i : ι) (γ : Curve X) : Prop := ∀ t, γ t ∈ D.chart i

/-- Project a patch path into X. -/
abbrev incl (i : ι) : C(D.chart i, X) := ⟨Subtype.val, continuous_subtype_val⟩

lemma fits_of_eq {i : ι} (c : Curve (D.chart i)) (hc : γ = (D.incl i).comp c) : D.LiesInPatch i γ :=
  hc ▸ fun u => (c u).property

def locallyRead (i : ι) (γ : Curve X) : G := by
  classical
  exact if h : D.LiesInPatch i γ then
    (D.read i).read ⟨fun t => ⟨γ t, h t⟩, by fun_prop⟩
  else 1

-- No equalities on indices here -- all local readings respect matches across any overlap.
lemma locallyRead_eq (i j : ι) (hi : D.LiesInPatch i γ) (c : Curve (D.chart j))
    (hc : γ = (D.incl j).comp c) : D.locallyRead i γ = (D.read j).read c := by
  unfold locallyRead; rw [dite_eq_left hi]; apply D.agree
  intro t
  exact DFunLike.congr_fun hc t

lemma locallyRead_consistent (i j : ι) (hi : D.LiesInPatch i γ) (hj : D.LiesInPatch j γ) :
    D.locallyRead i γ = D.locallyRead j γ := by
  unfold locallyRead; rw [dite_eq_left hi, dite_eq_left hj]; exact D.agree _ _ _ _ fun _ => rfl

lemma locallyRead_const (i : ι) (x : X) : D.locallyRead i (.const I x) = 1 := by
  unfold locallyRead; split_ifs with h
  · exact (D.read i).const (⟨x, h 0⟩ : D.chart i)
  · rfl

lemma fits_part (i : ι) {a b : I} (h : a ≤ b) :
    D.LiesInPatch i (part γ a b) ↔ Icc a b ⊆ γ ⁻¹' D.chart i := by
  rw [← image_subset_iff, ← part_range γ h, range_subset_iff]
  rfl

lemma fits_part_sub {i : ι} {a b s t : I} (ha : a ≤ s) (hb : s ≤ t) (hc : t ≤ b)
    (h : D.LiesInPatch i (part γ a b)) : D.LiesInPatch i (part γ s t) := by
  rw [D.fits_part _ hb]; apply (Icc_subset_Icc ha hc).trans
  exact (D.fits_part _ (ha.trans (hb.trans hc))).1 h

lemma locallyRead_split (i : ι) (t : I) (h : D.LiesInPatch i γ) :
    D.locallyRead i γ = D.locallyRead i (part γ 0 t) * D.locallyRead i (part γ t 1) := by
  let c : Curve (D.chart i) := ⟨fun s => ⟨γ s, h s⟩, by fun_prop⟩
  have hc : γ = (D.incl i).comp c := rfl
  rw [D.locallyRead_eq i i h c hc,
    D.locallyRead_eq i i (fun s => h (Icc.convexComb 0 t s)) (part c 0 t) (by rw [hc, part_map]),
    D.locallyRead_eq i i (fun s => h (Icc.convexComb t 1 s)) (part c t 1) (by rw [hc, part_map])]
  exact (D.read i).split _ _

lemma locallyRead_part_split (i : ι) {a b c : I} (hab : a ≤ b) (hbc : b ≤ c)
    (h : D.LiesInPatch i (part γ a c)) :
    D.locallyRead i (part γ a c) = D.locallyRead i (part γ a b) * D.locallyRead i (part γ b c) := by
  obtain ⟨t, ht⟩ := subparam hab hbc
  rw [D.locallyRead_split _ t h, part_part, part_part, ht]
  simp only [Icc.convexComb_zero, Icc.convexComb_one]

/-- A solution up to time b (no continuity condition). -/
def IsDevelopment (γ : Curve X) (v : I → G) (b : I) : Prop :=
  v 0 = 1 ∧ ∀ (s t : I) (i : ι), s ≤ t → t ≤ b → D.LiesInPatch i (part γ s t) →
    v t = v s * D.locallyRead i (part γ s t)

lemma IsDevelopment.extend {D : DescentData X ι G} {v : I → G} {a b : I} (h : D.IsDevelopment γ v a)
    (_hab : a ≤ b) {i : ι} (fix : D.LiesInPatch i (part γ a b)) :
    ∃ w, D.IsDevelopment γ w b := by
  classical
  let w := fun t : I => if t ≤ a then v t else v a * D.locallyRead i (part γ a t)
  have hw' (t : I) (ht : a ≤ t) : w t = v a * D.locallyRead i (part γ a t) := by
    dsimp [w]; split_ifs with h
    · have e : a = t := le_antisymm ht h
      simp [e, D.locallyRead_const]
    · rfl
  refine ⟨w, ?_, ?_⟩
  · show (if _ then _ else _) = _
    rw [ite_eq_left (show (0 : I) ≤ a from bot_le)]
    exact h.1
  intro s t j st tb fit
  by_cases ta : t ≤ a
  · show (if _ then _ else _) = (if _ then _ else _) * _
    rw [ite_eq_left ta, ite_eq_left (st.trans ta)]
    exact h.2 s t j st ta fit
  replace atle : a ≤ t := le_of_not_ge ta
  by_cases sa : s ≤ a
  · have fit₁ := D.fits_part_sub (s := s) le_rfl sa atle fit
    have fit₂ := D.fits_part_sub sa atle (s := a) (t := t) le_rfl fit
    rw [hw' _ atle]
    change v a * _ = (if _ then _ else _) * _
    rw [ite_eq_left sa, h.2 _ _ j sa le_rfl fit₁, D.locallyRead_part_split j sa atle fit,
      D.locallyRead_consistent i j (D.fits_part_sub le_rfl atle tb fix) fit₂]
    group
  · replace asle : a ≤ s := le_of_not_ge sa
    rw [hw' _ asle, hw' _ atle,
      D.locallyRead_consistent j i fit (D.fits_part_sub asle st tb fix),
      D.locallyRead_part_split i asle st (D.fits_part_sub le_rfl atle tb fix)]
    group

theorem subdivide (γ : Curve X) : ∃ (t : ℕ → I), t 0 = 0 ∧ Monotone t ∧ (∃ n, t n = 1) ∧
    (∀ n, ∃ i, D.LiesInPatch i (part γ (t n) (t (n+1)))) := by
  obtain ⟨t, ht, mon, ⟨n, hn⟩, H⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i ↦ (D.opens i).preimage γ.continuous) (fun t _ ↦ Set.mem_iUnion.2 (D.cover (γ t)))
  exact ⟨t, ht, mon, ⟨n, hn n le_rfl⟩, fun m => by
    obtain ⟨i, hi⟩ := H m; exact ⟨i, (D.fits_part _ (mon m.le_succ)).2 hi⟩⟩

theorem exists_solution (γ : Curve X) : ∃ v, D.IsDevelopment γ v 1 := by
  obtain ⟨t, ht, mon, ⟨n, hn⟩, pts⟩ := D.subdivide γ
  rw [← hn]
  clear hn
  induction n with
  | zero =>
    rw [ht]
    refine ⟨fun _ => 1, rfl, ?_⟩
    intro s t i st t0 _
    have e : s = t := le_antisymm st (le_trans t0 bot_le)
    simp [e, D.locallyRead_const]
  | succ n ih =>
    obtain ⟨i, hi⟩ := pts n
    obtain ⟨v, hv⟩ := ih
    exact hv.extend (mon n.le_succ) hi

lemma solution_end_unique {v w : I → G} (hv : D.IsDevelopment γ v 1) (hw : D.IsDevelopment γ w 1) :
    v 1 = w 1 := by
  obtain ⟨t, ht, mon, ⟨n, hn⟩, pts⟩ := D.subdivide γ
  rw [← hn]
  clear hn
  induction n with
  | zero => rw [ht, hv.1, hw.1]
  | succ n ih =>
    obtain ⟨i, hi⟩ := pts n
    rw [hv.2 _ _ _ (mon n.le_succ) le_top hi, hw.2 _ _ _ (mon n.le_succ) le_top hi, ih]

/-- The reading on curve endpoints. -/
def solution (γ : Curve X) := Classical.choose (D.exists_solution γ)

theorem solution_spec (γ : Curve X) : D.IsDevelopment γ (D.solution γ) 1 :=
  Classical.choose_spec (D.exists_solution γ)

def readGlobal (γ : Curve X) := D.solution γ 1

theorem global_of_fit (i : ι) (h : D.LiesInPatch i γ) : D.readGlobal γ = D.locallyRead i γ := by
  unfold readGlobal
  simpa [(D.solution_spec γ).1] using
    (D.solution_spec γ).2 0 1 i bot_le le_rfl (by simpa using h)

theorem readGlobal_part {v : I → G} (hv : D.IsDevelopment γ v 1) {a b : I} (hab : a ≤ b) :
    D.readGlobal (part γ a b) = (v a)⁻¹ * v b := by
  let φ := Icc.convexComb a b
  let w := fun t => (v a)⁻¹ * v (φ t)
  have hw : D.IsDevelopment (part γ a b) w 1 := by
    refine ⟨by simp [w, φ], ?_⟩
    intro s t i hst _ hs
    have h : φ s ≤ φ t := convex_mono hab hst
    rw [part_part] at hs ⊢
    change (v a)⁻¹ * v (φ t) = _
    rw [hv.2 _ _ i h le_top hs, ← mul_assoc]
  rw [readGlobal, D.solution_end_unique (D.solution_spec _) hw]; simp [w, φ]

lemma global_split (a : I) :
    D.readGlobal γ = D.readGlobal (part γ 0 a) * D.readGlobal (part γ a 1) := by
  rw [D.readGlobal_part (D.solution_spec γ) (show (0 : I) ≤ a from bot_le),
    D.readGlobal_part (D.solution_spec γ) (show a ≤ 1 from le_top)]
  simp only [(D.solution_spec γ).1, readGlobal, inv_one, one_mul, mul_inv_cancel_left]

lemma global_comp {a b c : I} (h : a ≤ b) (h' : b ≤ c) : D.readGlobal (part γ a b) *
    D.readGlobal (part γ b c) = D.readGlobal (part γ a c) := by
  rw [D.readGlobal_part (D.solution_spec γ) h, D.readGlobal_part (D.solution_spec γ) h',
    D.readGlobal_part (D.solution_spec γ) (h.trans h')]
  group

lemma global_const (x : X) : D.readGlobal (.const I x) = 1 := by
  obtain ⟨i, hi⟩ := D.cover x
  rw [D.global_of_fit i (fun _ => hi), D.locallyRead_const]

end
end DescentData

end OAI.AlgebraicTopology.GroupoidVanKampen

/-!
## A van Kampen theorem via subdivision of the square

For **group-valued** transports, we prove unrestricted descent over an open cover.
-/

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open Set unitInterval
variable {X G ι : Type*} [TopologicalSpace X] [Group G]
namespace DescentData
noncomputable section
variable (D : DescentData X ι G) (F : ParamSquare X)

lemma global_read_of_patch (i : ι) (c : Curve (D.chart i)) :
    D.readGlobal ((D.incl i).comp c) = (D.read i).read c := by
  have H := D.fits_of_eq c rfl
  rw [D.global_of_fit i H]
  exact D.locallyRead_eq _ _ H _ rfl

lemma rect_square (i : ι) (a b c d : I) (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ p ∈ Icc a b ×ˢ Icc c d, F p ∈ D.chart i) :
    D.readGlobal (part (row F a) c d) * D.readGlobal (part (col F d) a b) =
      D.readGlobal (part (col F c) a b) * D.readGlobal (part (row F b) c d) := by
  have h' (z : I × I) : rect F a b c d z ∈ D.chart i :=
    h (Icc.convexComb a b z.1, Icc.convexComb c d z.2)
      ⟨⟨Icc.le_convexComb hab _, Icc.convexComb_le hab _⟩,
       ⟨Icc.le_convexComb hcd _, Icc.convexComb_le hcd _⟩⟩
  let K : ParamSquare (D.chart i) := ⟨fun z => ⟨rect F a b c d z, h' z⟩, by fun_prop⟩
  let J := rect F a b c d
  suffices D.readGlobal (row J 0) * D.readGlobal (col J 1) =
      D.readGlobal (col J 0) * D.readGlobal (row J 1) by simpa [J,row_rect,col_rect] using this
  have hj : J = (D.incl i).comp K := rfl
  rw [hj]; simp only [row_map, col_map, D.global_read_of_patch]
  exact (D.read i).square _

private lemma squares_trans (A B C U V W D : G) (h : A * U = V * B)
    (h' : C * W = U * D) : A * C * W = V * (B * D) := by
  rw [mul_assoc, h', ←mul_assoc, h, mul_assoc]

private lemma squares_trans' (A B C U V W D : G) (h : A * U = V * B)
    (h' : B * W = C * D) : A * (U * W) = V * C * D := by
  rw [←mul_assoc, h, mul_assoc, h', mul_assoc]

theorem global_square : D.readGlobal (row F 0) * D.readGlobal (col F 1) =
    D.readGlobal (col F 0) * D.readGlobal (row F 1) := by
  obtain ⟨t, ht, mon, ⟨n, hn⟩, H⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
    (fun i ↦ (D.opens i).preimage F.continuous) (fun u _ ↦ Set.mem_iUnion.2 (D.cover (F u)))
  let R (t c d : I) := D.readGlobal (part (row F t) c d)
  let C (t a b : I) := D.readGlobal (part (col F t) a b)
  have strip (m j : ℕ) :
      R (t m) (t 0) (t j) * C (t j) (t m) (t (m+1)) =
        C (t 0) (t m) (t (m+1)) * R (t (m+1)) (t 0) (t j) := by
    induction j with
    | zero => simp [R, D.global_const]
    | succ j ih =>
      have split (x : I) : R x (t 0) (t (j+1)) = R x (t 0) (t j) * R x (t j) (t (j+1)) :=
        (D.global_comp (mon j.zero_le) (mon j.le_succ)).symm
      rw [split, split]
      apply squares_trans _ _ _ _ _ _ _ ih
      obtain ⟨i, hi⟩ := H m j
      exact D.rect_square F i _ _ _ _ (mon m.le_succ) (mon j.le_succ) (fun _ h => hi h)
  have full (m : ℕ) : R (t 0) (t 0) (t n) * C (t n) (t 0) (t m) =
      C (t 0) (t 0) (t m) * R (t m) (t 0) (t n) := by
    induction m with
    | zero => simp [C, D.global_const]
    | succ m ih =>
      have split (x : I) : C x (t 0) (t (m+1)) = C x (t 0) (t m) * C x (t m) (t (m+1)) :=
        (D.global_comp (mon m.zero_le) (mon m.le_succ)).symm
      rw [split, split]
      exact squares_trans' _ _ _ _ _ _ _ ih (strip m n)
  simpa [C, R, ht, hn n le_rfl] using full n

/-- Apply van Kampen to glue the compatible transports over the open cover. -/
def glued : Transport X G where
  read := D.readGlobal
  const := D.global_const
  split _ := D.global_split
  square := D.global_square

theorem glued_patch (i : ι) : D.glued.pull (D.incl i) = D.read i :=
  Transport.ext (funext fun c => D.global_read_of_patch i c)

theorem glued_unique (T : Transport X G) (h : ∀ i, T.pull (D.incl i) = D.read i) :
    T = D.glued := by
  apply Transport.ext
  funext γ
  let v := fun a => T.read (part γ 0 a)
  have hv : D.IsDevelopment γ v 1 := by
    refine ⟨by simp [v, T.const], ?_⟩
    intro s t i hst _ fit
    dsimp [v]
    rw [T.sub_split _ (show (0 : I) ≤ s from bot_le) hst]
    let c : Curve (D.chart i) := ⟨fun u => ⟨part γ s t u, fit u⟩, by fun_prop⟩
    have he : part γ s t = (D.incl i).comp c := rfl
    rw [D.locallyRead_eq i i fit c he, he, ← h]
    rfl
  change _ = D.readGlobal γ
  rw [readGlobal, D.solution_end_unique (D.solution_spec γ) hv]; simp [v]

end
end DescentData

/-- Restriction along an open cover detects equality of path transports. -/
theorem Transport.ext_of_cover (T T' : Transport X G) (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (cover : ∀ x : X, ∃ i, x ∈ U i)
    (incl : (i : ι) → C(U i, X)) (hi : ∀ i (x : U i), incl i x = x)
    (h : ∀ i, T.pull (incl i) = T'.pull (incl i)) : T = T' := by
  let D : DescentData X ι G := {
    chart := U
    opens := ho
    cover := cover
    read := fun i => T.pull (incl i)
    agree i j c d H := by
      change T.read _ = T.read _
      apply congrArg T.read
      ext
      simp only [ContinuousMap.comp_apply, hi, H] }
  have eq (i) : D.incl i = incl i := by
    apply ContinuousMap.ext; exact fun x => (hi i x).symm
  exact (D.glued_unique T fun i => by rw [eq]).trans
    (D.glued_unique T' fun i => by rw [eq, ← h]).symm

end OAI.AlgebraicTopology.GroupoidVanKampen
