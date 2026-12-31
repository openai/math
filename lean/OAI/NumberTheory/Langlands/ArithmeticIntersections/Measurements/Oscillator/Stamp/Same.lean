module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Quote
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Rack.RackLaws

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

namespace Stamp

/-- Equality of stamps up to reindexing. -/
def Same (T U : Stamp s p N L) : Prop :=
  T.rack.Same U.rack ∧
  ∃ e : T.tag.Val ≃ U.tag.Val,
    (∀ x i j, T.tag.fmt.eqAt x i j ↔ U.tag.fmt.eqAt x (e i) (e j)) ∧
    (∀ i, T.tag.score i = U.tag.score (e i)) ∧
    (∀ l i, T.val l i = U.val l (e i))

namespace Same

variable {T U V W : Stamp s p N L}

@[refl] lemma refl (T : Stamp s p N L) : T.Same T :=
  ⟨.refl _, .refl _, fun _ _ _ ↦ .rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[symm] lemma symm (h : T.Same U) : U.Same T := by
  obtain ⟨hr, e, hf, hs, hv⟩ := h
  exact ⟨hr.symm, e.symm, fun _ _ _ ↦ by simp [hf],
    fun _ ↦ by simp [hs], fun _ _ ↦ by simp [hv]⟩

lemma trans (h : T.Same U) (h' : U.Same V) : T.Same V := by
  obtain ⟨hr, e, hf, hs, hv⟩ := h
  obtain ⟨hr', e', hf', hs', hv'⟩ := h'
  exact ⟨hr.trans hr', e.trans e', fun _ _ _ ↦ (hf ..).trans (hf' ..),
    fun _ ↦ (hs _).trans (hs' _), fun _ _ ↦ (hv ..).trans (hv' ..)⟩

instance : Trans (Same (s := s) (p := p) (N := N) (L := L)) Same Same where
  trans := trans

lemma of_eq (h : T = U) : T.Same U := h ▸ refl _

lemma legal_le (h : T.Same U) {M : Osc p L} (ht : U.Legal M) : T.Legal M := by
  obtain ⟨hr, e, _, _, hv⟩ := h
  exact ⟨hr.symm.legal ht.1, fun _ _ ↦ by rw [hv]; exact ht.2 ..⟩

lemma legal (h : T.Same U) {M : Osc p L} : T.Legal M ↔ U.Legal M :=
  ⟨h.symm.legal_le, h.legal_le⟩

lemma pair (h : T.Same U) (h' : V.Same W) : (T.pair V).Same (U.pair W) := by
  obtain ⟨hr, e, hf, hs, hv⟩ := h
  obtain ⟨hr', e', hf', hs', hv'⟩ := h'
  exact ⟨hr.join hr', e.prodCongr e', fun _ _ _ ↦ and_congr (hf ..) (hf' ..),
    fun _ ↦ congrArg₂ (· + ·) (hs _) (hs' _),
    fun _ _ ↦ congrArg₂ (· * ·) (hv ..) (hv' ..)⟩

lemma pull (h : T.Same U) {L' : Type} (g : L' → L) :
    (T.pull g).Same (U.pull g) := by
  obtain ⟨hr, e, hf, hs, hv⟩ := h
  exact ⟨hr.map (·.pull g), e, hf, hs, fun _ _ ↦ hv ..⟩

lemma rename (h : T.Same U) (g : Equiv.Perm Var) :
    (T.rename g).Same (U.rename g) := by
  obtain ⟨hr, e, hf, hs, hv⟩ := h
  exact ⟨hr.map (·.rename g), e, hf, hs, fun l i ↦ congrArg
    (fun v : s.ι → Poly p Var ↦ fun j ↦ MvPolynomial.rename g (v j)) (hv l i)⟩

lemma move (h : T.Same U) {N' : Type} (g : Book N → Book N') :
    (T.move g).Same (U.move g) := by
  obtain ⟨hr, e, hf, hs, hv⟩ := h
  refine ⟨hr, e, fun x i j ↦ ?_, hs, hv⟩
  rw [Tensor.Format.map_eqAt, Tensor.Format.map_eqAt]
  simp only [hf]

lemma shift (h : T.Same U) (c : ℝ) : (T.shift c).Same (U.shift c) := by
  obtain ⟨hr, e, hf, hs, hv⟩ := h
  exact ⟨hr, e, hf, fun i ↦ congrArg (· + c) (hs i), hv⟩

variable (T U V W)

lemma assoc : ((T.pair U).pair V).Same (T.pair (U.pair V)) :=
  ⟨Rack.Same.assoc .., .prodAssoc .., fun _ _ _ ↦ and_assoc, fun _ ↦ add_assoc ..,
    fun _ _ ↦ mul_assoc ..⟩

lemma comm : (T.pair U).Same (U.pair T) :=
  ⟨Rack.Same.comm .., .prodComm .., fun _ _ _ ↦ and_comm, fun _ ↦ add_comm ..,
    fun _ _ ↦ mul_comm ..⟩

lemma pair_one : (T.pair .one).Same T :=
  ⟨Rack.Same.join_nil .., .prodPUnit _, fun _ _ _ ↦ and_iff_left (Tensor.Format.triv_eqAt ..),
    fun _ ↦ add_zero _, fun _ _ ↦ mul_one _⟩

lemma one_pair : (Stamp.one.pair T).Same T :=
  (comm ..).trans (pair_one _)

lemma left_comm : (T.pair (U.pair V)).Same (U.pair (T.pair V)) :=
  (assoc ..).symm.trans (((comm ..).pair (refl _)).trans (assoc ..))

lemma right_comm : ((T.pair U).pair V).Same ((T.pair V).pair U) :=
  (assoc ..).trans (((refl _).pair (comm ..)).trans (assoc ..).symm)

lemma pair_pair_pair_comm :
    ((T.pair U).pair (V.pair W)).Same ((T.pair V).pair (U.pair W)) :=
  (assoc ..).trans (((refl _).pair (left_comm ..)).trans (assoc ..).symm)

end Same
end Stamp

namespace Stamp

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Erasure eraseSum)

/-- A stamp erasure, of cost at most c, from T to U.
`live` need only include tags with nonzero entry at some label. -/
def Thin (T U : Stamp s p N L) (c : ℝ) : Prop :=
  T.rack.Same U.rack ∧
  ∃ (q : T.tag.Val → Option U.tag.Val) (live : T.tag.Val → Prop),
    Erasure T.tag.fmt U.tag.fmt live q ∧
    (∀ l t, ∀ᶠ i in s.U, T.val l t i ≠ 0 → live t) ∧
    (∀ t u, live t → q t = some u → U.tag.score u ≤ T.tag.score t + c) ∧
    (∀ l u, ∀ᶠ i in s.U, U.val l u i = eraseSum q (fun t ↦ T.val l t i) u)

namespace Thin

variable {T U V W : Stamp s p N L} {c : ℝ}

lemma pair_right (h : T.Thin U c) (V : Stamp s p N L) :
    (T.pair V).Thin (U.pair V) c := by
  classical
  obtain ⟨hr, q, live, he, hs, hc, hv⟩ := h
  let f : T.tag.Val × V.tag.Val → Option (U.tag.Val × V.tag.Val) :=
    fun (t, v) ↦ (q t).map (·, v)
  have fs : ∀ t v u w, f (t, v) = some (u, w) ↔ q t = some u ∧ v = w := by
    intros; simp [f]
  refine ⟨hr.join (.refl _), f, fun tv ↦ live tv.1, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨t, v⟩ ht hq
    obtain ⟨x, hx⟩ := he.drop t ht (by simpa [f] using hq)
    exact ⟨x, fun tv hl heq ↦ by simp [f, hx tv.1 hl heq.1]⟩
  · rintro ⟨t, v⟩ ⟨t', v'⟩ ht ht' ⟨u, w⟩ ⟨u', w'⟩ hq hq' x hx
    obtain ⟨hh, rfl⟩ := (fs ..).mp hq
    obtain ⟨hh', rfl⟩ := (fs ..).mp hq'
    exact ⟨he.localize t t' ht ht' _ _ hh hh' x hx.1, hx.2⟩
  · intro l tv
    filter_upwards [hs l tv.1] with i hi
    exact fun h ↦ hi (left_ne_zero_of_mul h)
  · rintro ⟨t, v⟩ ⟨u, w⟩ ht hq
    obtain ⟨hh, rfl⟩ := (fs ..).mp hq
    simp only
    linarith [hc _ _ ht hh]
  · rintro l ⟨u, v⟩
    filter_upwards [hv l u] with i hi
    change U.val l u i * V.val l v i = _
    rw [hi]
    let := Fintype.ofFinite T.tag.Val
    let := Fintype.ofFinite V.tag.Val
    simp [eraseSum, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
      fs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hq : q t = some u <;> simp [hq]

lemma mono (h : T.Thin U c) {d : ℝ} (hc : c ≤ d) : T.Thin U d := by
  obtain ⟨hr, q, l, e, s, w, v⟩ := h
  exact ⟨hr, q, l, e, s, fun t u ht hu ↦ (w t u ht hu).trans (by gcongr), v⟩

lemma pull (h : T.Thin U c) {L' : Type} (g : L' → L) :
    (T.pull g).Thin (U.pull g) c := by
  obtain ⟨hr, q, l, e, s, w, v⟩ := h
  exact ⟨hr.map (·.pull g), q, l, e, fun x ↦ s (g x), w, fun x ↦ v (g x)⟩

lemma rename (h : T.Thin U c) (e : Equiv.Perm Var) :
    (T.rename e).Thin (U.rename e) c := by
  classical
  obtain ⟨hr, q, live, he, hs, hc, hv⟩ := h
  refine ⟨hr.map (·.rename e), q, live, he, ?_, hc, ?_⟩
  · intro l t
    filter_upwards [hs l t] with i hi
    exact fun h ↦ hi (fun he ↦ h (by simp [he]))
  · intro l u
    filter_upwards [hv l u] with i hi
    let := Fintype.ofFinite T.tag.Val
    simp [hi, eraseSum, finsum_eq_sum_of_fintype, apply_ite]

lemma total (hr : T.rack.Same U.rack) (f : T.tag.Val → U.tag.Val)
    (fmt : ∀ x t t', T.tag.fmt.eqAt x t t' → U.tag.fmt.eqAt x (f t) (f t'))
    (score : ∀ t, U.tag.score (f t) ≤ T.tag.score t + c)
    (eq : ∀ l u, ∀ᶠ i in s.U, U.val l u i =
      eraseSum (fun t ↦ some (f t)) (fun t ↦ T.val l t i) u) :
    T.Thin U c := by
  refine ⟨hr, _, fun _ ↦ True, ⟨?_, ?_⟩, by simp, ?_, eq⟩
  · simp
  · rintro _ _ _ _ _ _ ⟨⟩ ⟨⟩ x
    exact fmt x _ _
  · rintro _ _ _ ⟨⟩
    exact score _

lemma equiv (hr : T.rack.Same U.rack) (f : T.tag.Val ≃ U.tag.Val)
    (fmt : ∀ x t t', T.tag.fmt.eqAt x t t' → U.tag.fmt.eqAt x (f t) (f t'))
    (score : ∀ t, U.tag.score (f t) ≤ T.tag.score t + c)
    (eq : ∀ l t, ∀ᶠ i in s.U, T.val l t i = U.val l (f t) i) :
    T.Thin U c := by
  refine total hr f fmt score fun l u ↦ ?_
  obtain ⟨t, rfl⟩ := f.surjective u
  filter_upwards [eq l t] with i hi
  classical
  let := Fintype.ofFinite T.tag.Val
  simp [eraseSum, finsum_eq_sum_of_fintype, hi]

end Thin

lemma Same.thin {T U : Stamp s p N L} (h : T.Same U) : T.Thin U 0 := by
  obtain ⟨hr, e, hf, hs, hv⟩ := h
  exact Thin.equiv hr e (fun _ _ _ ↦ (hf ..).mp) (by simp [hs]) (by simp [hv])

lemma thin_shift (T : Stamp s p N L) (c : ℝ) : T.Thin (T.shift c) c :=
  Thin.equiv (.refl _) (.refl _) (fun _ _ _ ↦ id) (fun _ ↦ le_rfl)
    (fun _ _ ↦ .of_forall fun _ ↦ rfl)

lemma shift_thin (T : Stamp s p N L) (c : ℝ) : (T.shift c).Thin T (-c) :=
  Thin.equiv (.refl _) (.refl _) (fun _ _ _ ↦ id) (fun _ ↦ (add_neg_cancel_right ..).symm.le)
    (fun _ _ ↦ .of_forall fun _ ↦ rfl)

end Stamp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
