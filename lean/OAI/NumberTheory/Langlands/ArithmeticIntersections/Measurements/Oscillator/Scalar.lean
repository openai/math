module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.QuoteCaps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.QuoteTensor

/-!
Attaching scalar tags to an oscillator measurement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}}

open MvPolynomial

variable {X : Type}

lemma Tame.coeffs {S : s.ι → Set (Poly p X)} (h : Tame s S) :
    LocalAdm s (fun i ↦ {c | ∃ P ∈ S i, ∃ d, c = P.coeff d}) := by
  constructor
  · filter_upwards [h.defined] with E hE
    filter_upwards [hE] with i hi
    rintro _ ⟨P, hp, d, rfl⟩
    exact hi P hp d
  · obtain ⟨d, hd⟩ := h.grade
    refine ⟨-d, ?_⟩
    filter_upwards [hd] with i hi
    rintro _ ⟨P, hp, a, rfl⟩
    simpa using hi P hp a

lemma tame_C_image {S : s.ι → Set (QpBar p)} (h : LocalAdm s S) :
    Tame s (X := X) (fun i ↦ C '' S i) := by
  constructor
  · exact ⟨0, by simp⟩
  · obtain ⟨c, hc⟩ := h.bound
    exact ⟨-c, hc.mono fun _ hi _ ⟨x, hx, e⟩ ↦ e ▸ gauss_C (hi x hx)⟩
  · filter_upwards [h.fixed] with E hE
    exact hE.mono fun _ hi _ ⟨_, hx, e⟩ ↦ e ▸ defined_C (hi hx)

lemma tame_C {a : s.ι → QpBar p} (h : LocalAdm s (fun i ↦ {a i})) :
    Tame s (X := X) (fun i ↦ {C (a i)}) := by
  simpa using tame_C_image (X := X) h

lemma Osc.legal_C_iff {M : Osc p L} {l : L} {a : s.ι → QpBar p} :
    M.Legal s l (fun i ↦ C (a i)) ↔ LocalAdm s (fun i ↦ {a i}) :=
  ⟨fun h ↦ h.tame.coeffs.mono (.of_forall fun _ ↦ Set.singleton_subset_iff.mpr
    ⟨_, rfl, 0, by simp⟩),
    fun h ↦ legal_here (t := 0) (fun _ ↦ here_C _) (tame_C h)⟩

namespace Stamp

/-- A stamp comprising scalar sequences (constant polynomials). -/
abbrev scalar (T : Tag N) (a : L → T.Val → s.ι → QpBar p) : Stamp s p N L :=
  ⟨T, (fun l t i ↦ C (a l t i)), .nil⟩

abbrev fixed (T : Tag N) (a : L → T.Val → QpBar p) : Stamp s p N L :=
  scalar T (fun l t _ ↦ a l t)

open Classical in
abbrev code (T : Tag N) (g : L → T.Val) : Stamp s p N L :=
  fixed T (fun l t ↦ if g l = t then 1 else 0)

variable {I : Type} [Finite I]

abbrev ticket (x : Book N) (g : L → I) (v : I → ℝ) : Stamp s p N L :=
  code (.single x v) g

abbrev record (x : Book N) (g : L → I) : Stamp s p N L :=
  ticket x g 0

variable {T : Tag N} {M : Osc p L}

lemma legal_scalar_iff {a : L → T.Val → s.ι → QpBar p} :
    (scalar T a).Legal M ↔ ∀ l t, LocalAdm s (fun i ↦ {a l t i}) := by
  rw [Legal, and_iff_right (show (scalar T a).rack.Legal M from Rack.legal_nil M)]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ Osc.legal_C_iff

@[simp] lemma legal_fixed (a : L → T.Val → QpBar p) :
    (fixed (s := s) T a).Legal M :=
  ⟨Rack.legal_nil M, fun _ _ ↦ (Osc.here_C (t := 0) _).legal⟩

@[simp] lemma legal_code (g : L → T.Val) : (code (s := s) T g).Legal M :=
  legal_fixed _

@[simp] lemma legal_ticket (x : Book N) (g : L → I) (v : I → ℝ) :
    (ticket (s := s) x g v).Legal M := legal_code _

@[simp] lemma legal_record (x : Book N) (g : L → I) :
    (record (s := s) x g).Legal M := legal_ticket _ _ _

end Stamp


lemma scalar_valid (f : Frame s) {M : Osc p L} {T : Tag N} {a : L → T.Val → s.ι → QpBar p}
    (h : (Stamp.scalar T a).Legal M) :
    Valid (localBudget f p) .one .one T (fun l t i _ _ ↦ a l t i) := by
  refine ⟨rfl, fun l t ↦ .forward ⟨rfl, ?_⟩ (fun e ↦ Empty.elim e)⟩
  exact (Stamp.legal_scalar_iff.mp h l t).mono
    (.of_forall fun _ _ ⟨_, _, he⟩ ↦ he)

namespace Frame

variable {f : Frame s} {r : Reader s (QpBar p) N D} [Finite L]
variable {M : Osc p L} {T : Stamp s p N L} {G : Gate s p L}

variable [Process]
variable (law : r.Law (localBudget f p))
include law

variable [Helpers] (d : Penalty) (c : Caps)

lemma capGate_scalar (hm : M.Valid) (ht : T.Legal M) (hg : G.Legal M)
    {A : Tag N} {a : L → A.Val → s.ι → QpBar p} (ha : (Stamp.scalar A a).Legal M) :
    f.capGate r M d c ((Stamp.scalar A a).pair T) G =
      r.read .one .one A (fun l t i _ _ ↦ a l t i) * f.capGate r M d c T G := by
  have va := scalar_valid f ha
  have vg := Process.validGate f d c hm ht hg
  refine Eq.trans ?_ (law.tensor va vg)
  refine (Helpers.iso law (tensor_valid va vg) (Iso.left _).symm (Iso.left _).symm
    (.prodAssoc ..) (fun _ _ _ ↦ and_assoc) (fun _ ↦ add_assoc ..) ?_).2
  rintro l ⟨⟨t, u⟩, v⟩
  refine .of_forall fun i y x ↦ ?_
  let K := f.kernel M c l i y.1.1 x.1.1
  let s := a l t i
  let P := T.val l u i
  let Q := G.val l v i y.2 x.2
  let R := T.rack.val l i y.1.2 x.1.2
  change K (C s * P * R * Q) = s • K (P * R * Q)
  rw [mul_assoc (C s)]
  rw [mul_assoc, ← smul_eq_C_mul, map_smul]

lemma dampGate_scalar (hm : M.Valid) (ht : T.Legal M) (hg : G.Legal M)
    {A : Tag N} {a : L → A.Val → s.ι → QpBar p} (ha : (Stamp.scalar A a).Legal M) :
    f.dampGate r M d ((Stamp.scalar A a).pair T) G =
      r.read .one .one A (fun l t i _ _ ↦ a l t i) * f.dampGate r M d T G := by
  unfold dampGate
  rw [Probe.mul_iSup]
  exact iSup_congr fun c ↦ capGate_scalar law d c hm ht hg ha

variable (hm : M.Valid) (ht : T.Legal M)
include hm ht

lemma cap_scalar {A : Tag N} {a : L → A.Val → s.ι → QpBar p}
    (ha : (Stamp.scalar A a).Legal M) :
    f.cap r M d c ((Stamp.scalar A a).pair T) =
      r.read .one .one A (fun l t i _ _ ↦ a l t i) * f.cap r M d c T := by
  rw [← capGate_one law hm (ha.pair ht) 0, ← capGate_one law hm ht 0]
  exact capGate_scalar law d c hm ht (Gate.legal_one 0 M) ha

lemma damp_scalar {A : Tag N} {a : L → A.Val → s.ι → QpBar p}
    (ha : (Stamp.scalar A a).Legal M) :
    f.damp r M d ((Stamp.scalar A a).pair T) =
      r.read .one .one A (fun l t i _ _ ↦ a l t i) * f.damp r M d T := by
  unfold damp
  rw [Probe.mul_iSup]
  exact iSup_congr fun c ↦ cap_scalar law d c hm ht ha

variable {I : Type} [Finite I]

lemma cap_fixed (A : Tag N) (a : L → A.Val → QpBar p) :
    f.cap r M d c ((Stamp.fixed A a).pair T) =
      r.read .one .one A (fun l t _ _ _ ↦ a l t) * f.cap r M d c T :=
  cap_scalar law d c hm ht (Stamp.legal_fixed a)

open Classical in
lemma cap_code (A : Tag N) (g : L → A.Val) :
    f.cap r M d c ((Stamp.code A g).pair T) =
      r.read .one .one A (fun l t _ _ _ ↦ if g l = t then 1 else 0) * f.cap r M d c T :=
  cap_fixed law d c hm ht A _

lemma cap_ticket (x : Book N) (g : L → I) (v : I → ℝ) :
    f.cap r M d c ((Stamp.ticket x g v).pair T) =
      r.ticket x g v * f.cap r M d c T :=
  cap_code law d c hm ht (.single x v) g

lemma cap_record (x : Book N) (g : L → I) :
    f.cap r M d c ((Stamp.record x g).pair T) =
      r.record x g * f.cap r M d c T :=
  cap_ticket law d c hm ht x g 0

lemma capGate_record (hg : G.Legal M) (x : Book N) (g : L → I) :
    f.capGate r M d c ((Stamp.record x g).pair T) G =
      r.record x g * f.capGate r M d c T G :=
  capGate_scalar law d c hm ht hg (Stamp.legal_record x g)

lemma damp_fixed (A : Tag N) (a : L → A.Val → QpBar p) :
    f.damp r M d ((Stamp.fixed A a).pair T) =
      r.read .one .one A (fun l t _ _ _ ↦ a l t) * f.damp r M d T :=
  damp_scalar law d hm ht (Stamp.legal_fixed a)

open Classical in
lemma damp_code (A : Tag N) (g : L → A.Val) :
    f.damp r M d ((Stamp.code A g).pair T) =
      r.read .one .one A (fun l t _ _ _ ↦ if g l = t then 1 else 0) * f.damp r M d T :=
  damp_fixed law d hm ht A _

lemma damp_ticket (x : Book N) (g : L → I) (v : I → ℝ) :
    f.damp r M d ((Stamp.ticket x g v).pair T) =
      r.ticket x g v * f.damp r M d T :=
  damp_code law d hm ht (.single x v) g

lemma damp_record (x : Book N) (g : L → I) :
    f.damp r M d ((Stamp.record x g).pair T) =
      r.record x g * f.damp r M d T :=
  damp_ticket law d hm ht x g 0

lemma dampGate_record (hg : G.Legal M) (x : Book N) (g : L → I) :
    f.dampGate r M d ((Stamp.record x g).pair T) G =
      r.record x g * f.dampGate r M d T G :=
  dampGate_scalar law d hm ht hg (Stamp.legal_record x g)

end Frame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
