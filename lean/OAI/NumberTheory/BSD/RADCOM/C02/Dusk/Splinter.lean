module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Swing
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Reading

/-! # Projections by tap certificates -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk
open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum Spectrum Virtual
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {A : Type}
  [CommRing A] [Algebra (Cp p) A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {u : Store S p A}
variable {r : S.Site} {T : Scene}

variable {F : Frame S} {x : F.M}



section
variable {v : Store S p A} {φ : u.B →ₐ[Cp p] v.B}
variable {c : E → S.Site} {U : Set E} {z y : u.B}

lemma Store.Extends.tap (e : u.Extends v φ) {l}
    (h : Free (Dusk.tap p l z) u.r) : Free (Dusk.tap p l (φ z)) v.r := by
  rw [← issue_tap]; exact e.free h

lemma Bound.push (h : Bound u.r c U z) (e : u.Extends v φ) :
    Bound v.r c U (φ z) := by
  obtain ⟨⟨_,h⟩,_,plan,k⟩ := h
  exact ⟨⟨_,e.tap h⟩,_,plan,fun f hf => let ⟨_,h⟩ := k f hf; ⟨_,e.tap h⟩⟩

lemma Splinter.push (h : Splinter u.r c U z y) (e : u.Extends v φ) :
    Splinter v.r c U (φ z) (φ y) := by
  obtain ⟨h,l,rfl,k⟩ := h
  refine ⟨h.push e,l.map φ,by rw [map_add,map_list_sum],fun _ hm => ?_⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨_,d,h⟩ := k _ ha
  exact ⟨_,d,h.push e⟩
end

lemma chart_zero : chart F x 0 = F.site x := by simp [chart]


variable {U : Set F.M} (s : Sat u)

lemma Bound.sat {z} (h : Bound u.r (chart F x) U z) (here : F.site x = r) :
    s.Eval r (s.of z) ∧ ∃ t, Plan U t ∧ s.Guards F.site t (s.of z) := by
  obtain ⟨⟨_,h⟩,_,plan,k⟩ := h
  rw [chart_zero,here] at h
  exact ⟨((s.tapped_of_iff ..).mpr h).eval,_,plan,fun f hf =>
    let ⟨a,h⟩ := k f hf; ⟨x,a,(s.tapped_of_iff ..).mpr h⟩⟩

variable {s}

lemma Splinter.reads (v : View F x r) {y z} (h : Splinter u.r (chart F x) U z y)
    {a} (hz : s.Reads v.place (s.of z) a) :
    s.Reads v.place (s.of y) ((v.model s).act.e v.base U a) := by
  obtain ⟨h,l,e,k⟩ := h
  obtain ⟨hy,_,plan,g⟩ := h.sat s v.here
  refine hz.proj v plan.cell hy
    (Sat.proj_guards _ plan hy g (l.map s.of) (by rw [e,map_add,map_list_sum]) fun _ hm => ?_)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨_,d,h⟩ := k _ ha
  obtain ⟨e,_,p,g⟩ := h.sat s v.here
  exact ⟨e,_,_,p,d.symm,g⟩


namespace Sat

lemma Keeps.bound {t z} (plan : Plan U t) (k : s.Keeps F.site x t z)
    (here : F.site x = r) (h : s.Eval r z) :
    ∀ᶠ i in s.lim, Bound (s.v i).r (chart F x) U (s.get i z) := by
  have hk : ∀ᶠ i in s.lim, HasFences (s.v i).r (chart F x) t (s.get i z) :=
    (eventually_all_finset t).mpr fun f hf =>
      let ⟨a,h⟩ := k f hf; h.mono fun i h => ⟨a,h⟩
  obtain ⟨a,h⟩ := h
  exact (hk.and h).mono fun i hi =>
    ⟨⟨a,by rw [chart_zero,here]; exact hi.2⟩,_,plan,hi.1⟩


lemma Reads.splinter (v : View F x r) (hU : IsCell U) {z a} (hz : s.Reads v.place z a) :
    ∃ y, s.Reads v.place y ((v.model s).act.e v.base U a) ∧
      ∀ᶠ i in s.lim, Splinter (s.v i).r (chart F x) U (s.get i z) (s.get i y) := by
  obtain ⟨_,plan⟩ := exists_plan hU
  obtain ⟨y,e,_,k,l,eq,g⟩ :=
    (hz.eval.capture_here _).pieces (direct F x v.here) hz.eval plan
  refine ⟨y,hz.proj v hU e (proj_guards _ plan e k.guards l eq fun z hm =>
    let ⟨e,_,_,_,p,d,k⟩ := g z hm; ⟨e,_,_,p,d,k.guards⟩),?_⟩
  have hk : ∀ᶠ i in s.lim, ∀ w ∈ l.toFinset, ∃ V, Disjoint U V ∧
      Bound (s.v i).r (chart F x) V (s.get i w) :=
    (eventually_all_finset _).mpr fun z hz =>
      let ⟨e,_,_,_,p,d,k⟩ := g z (List.mem_toFinset.mp hz)
      (k.bound p v.here e).mono fun _ hi => ⟨_,d.symm,hi⟩
  filter_upwards [k.bound plan v.here e, hk] with i hi hi'
  refine ⟨hi,l.map (s.get i),by rw [eq,map_add,map_list_sum],fun _ hm => ?_⟩
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  exact hi' _ (List.mem_toFinset.mpr hw)


end Sat

/-! ## Ghost iteration -/

section

variable {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (Cp p) A] [Algebra (Cp p) B]

lemma map_diff (φ : A →ₐ[Cp p] B) (g) :
    φ ∘ diff p g = diff p (φ ∘ g) := by
  funext i
  simp [diff]

lemma map_diff_iter (φ : A →ₐ[Cp p] B) (n : ℕ) (g) :
    φ ∘ (diff p)^[n] g = (diff p)^[n] (φ ∘ g) :=
  Function.Semiconj.iterate_right (f:=fun g => φ ∘ g) (map_diff φ) n g

lemma map_diff_iter_apply (φ : A →ₐ[Cp p] B) (n : ℕ) (g i) :
    φ ((diff p)^[n] g i) = (diff p)^[n] (φ ∘ g) i :=
  congrFun (map_diff_iter φ n g) _

end

lemma ghost_D {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
    (a : W p A) (i : ℤ) :
    W.ghost i (W.D a) =
      (p.val : Cp p)⁻¹ • (W.ghost i a - W.ghost (i-1) a ^ p.val) := by
  rw [W.ghost_eq,W.seq_D,W.ghost_eq,W.ghost_eq]
  rfl


lemma Sat.reads_diff_iter {q : Place r T} (n : ℕ) (j : ℤ) {g : ℤ → s.R} {a : W p (s.model q).A}
    (h : ∀ i ∈ Set.Icc (j-(n:ℤ)) j, s.Reads q (g i) (W.ghost i a)) :
    s.Reads q ((diff p)^[n] g j) (W.ghost j (W.D^[n] a)) := by
  induction n generalizing j with
  | zero => exact h j (by simp)
  | succ n ih =>
    have h' (k : ℤ) (lo : j-1 ≤ k) (hi : k ≤ j) :=
      ih k (fun i hi => h i (by rw [Set.mem_Icc] at hi ⊢; omega))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', diff, ghost_D]
    exact ((h' j (by omega) le_rfl).sub ((h' (j-1) le_rfl (by omega)).pow _)).smul _

open scoped Pointwise

lemma iter_supp (M : Model S (Cp p)) (F : Frame S) {U} (hU : IsCell U) {a : W p M.A}
    (ha : M.wact.e F U a = a) (n : ℕ) (j : ℤ) :
    M.act.e F (scale p j • U) (W.ghost j (W.D^[n] a)) = W.ghost j (W.D^[n] a) := by
  unfold scale
  rw [← M.ghost_e F hU]
  apply congrArg
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact M.D_support F hU ih


/-- Transport between jointly readable Witt ghost values. -/
lemma Sat.notch {y : F.M} {r' : S.Site} (v : View F x r) (w : View F y r')
    (hU : IsCell U) {a : W p (v.model s).A} {b : W p (w.model s).A}
    (joint : ∀ i, s.Joint v.place w.place (W.ghost i a) (W.ghost i b))
    (supp : (w.model s).wact.e w.base U b = b)
    {k : ℕ} {c d : ℝ} (ha : W.Deep k c a)
    (dom : ∀ q ∈ U, d + ⟪y-x,q⟫ ≤ c) :
    W.Deep k d b := by
  have joint' (n : ℕ) (i) : s.Joint v.place w.place
      (W.ghost i (W.D^[n] a)) (W.ghost i (W.D^[n] b)) := by
    induction n generalizing i with
    | zero => exact joint i
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ghost_D, ghost_D]
      exact ((ih i).sub ((ih _).pow _)).smul _
  obtain ⟨j,hj⟩ := W.exists_bound p (max c d)
  rw [mul_max_of_nonneg _ _ (W.qpow_pos p j).le, max_le_iff] at hj
  refine (W.deep_ghost hj.2).mpr fun n hn => ?_
  refine (joint' n j).move v w (hU.smul (scale_pos ..)) (iter_supp _ w.base hU supp _ _)
    ((W.deep_ghost hj.1).mp ha n hn) ?_
  rintro _ ⟨q,hq,rfl⟩
  rw [real_inner_smul_right]
  unfold scale
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (dom q hq) (W.qpow_pos p j).le


namespace View
variable {α : Type} [Finite α] [Nonempty α] {u : Store S p (α → Cp p)} {s : Sat u}
variable (v : View F x r)

variable (s) in
lemma wproj_supp (hU : IsCell U) (f) :
    (v.model s).wact.e v.base U (v.wproj s U f) = v.wproj s U f :=
  (v.model s).wact.idempotent v.base hU _

lemma move {y : F.M} {r' : S.Site} (w : View F y r') (hU : IsCell U)
    {f} (hx : u.Held (F.site x) f) (hy : u.Held (F.site y) f)
    {k : ℕ} {c d : ℝ} (ha : W.Deep k c (v.wproj s U f))
    (dom : ∀ q ∈ U, d + ⟪y-x,q⟫ ≤ c) :
    W.Deep k d (w.wproj s U f) := by
  refine Sat.notch v w hU (fun i => ?_) (w.wproj_supp s hU f) ha dom
  rw [wproj_apply, wproj_apply, Model.ghost_e _ v.base hU, Model.ghost_e _ w.base hU]
  rw [v.here] at hx
  rw [w.here] at hy
  exact Sat.Joint.proj v w (hU.smul (W.qpow_pos ..))
    ⟨_,s.ghost_symbol_reads _ hx _,s.ghost_symbol_reads _ hy _⟩
