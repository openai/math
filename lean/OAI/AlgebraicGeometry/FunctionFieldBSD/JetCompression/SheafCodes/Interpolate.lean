module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.SheafCodes.Signal
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.DilateSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Pi

/-!
# Long-jet interpolation

`Travel.interpolate` compares codes at a single jet with codes at e jets
of 1/e the length. The global sections restrict with low codimension,
detecting relations at marked points on both sides via the global signal.
We state the vanishing assumptions used here (`Ready`).
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Carrier Coding Endpoint

variable {k : Type} [Field k] {d cost : ℕ} {A S : Panel k d}
  {R : S.Path} {L : Dilation k d}

namespace Coding.Setup

variable (q : Setup d)

def padding (cost : ℕ) := (q.m + q.B + q.m) * cost + 2

def jetLength (cost : ℕ) := q.padding cost * (q.m * (d * q.s + q.c) + 1)

lemma jetLength_pos (cost : ℕ) : 0 < q.jetLength cost := by
  unfold jetLength padding; positivity

lemma jetLength_ge (cost : ℕ) :
    q.padding cost * (∑ j ∈ Finset.range q.m, (d * (q.s - j) + q.c)) ≤ q.jetLength cost := by
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _j ∈ Finset.range q.m, (d * q.s + q.c) :=
      Finset.sum_le_sum fun _ _ => Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _
    _ ≤ _ := by simp

end Coding.Setup

namespace Dilation.Travel

variable (T : L.Travel A R cost) (q : Setup d)

def long := T.e * q.jetLength cost

lemma long_pos : 0 < T.long q := Nat.mul_pos T.pos (q.jetLength_pos cost)

def short := T.e * q.padding cost

lemma short_pos : 0 < T.short q :=
  Nat.mul_pos T.pos (by unfold Setup.padding; positivity)

def φline := T.φ.line ^ T.long q

def σline := ∏ i, (T.σ i).line ^ q.jetLength cost

def negative := (T.φ.line ^ T.short q)⁻¹ * T.φ.line

def route := T.φline q * T.negative q

variable (M : (L.F.D q.m).Mod)

abbrev signalModule (b) := L.signalMod q M (T.route q) b

def Fades (D : L.B.Line) : Prop :=
  ∀ b, Subsingleton
    ((T.signalModule q M b).twist (((L.projK q b).lineMap D)⁻¹)).Sections

structure Ready : Prop where
  regular : TorsionFreeOver (L.proj q) M
  corner (b) : TorsionFreeOver (L.projK q b) (M.pb (L.F.κι b q.m q.B))
  acyclic : (M.twist (L.moving q T.φ.line)).Acyclic
  φ : T.Fades q M (T.φline q)
  σ : T.Fades q M (T.σline q)

abbrev outbound := T.φ.sliceCode q M (T.long_pos q)

abbrev inbound (i) := (T.σ i).sliceCode q M (q.jetLength_pos cost)

namespace Ready

variable {T q M} (h : T.Ready q M)

include h

lemma detects {D : L.B.Line} (hd : T.Fades q M D) {z : L.B.Raw}
    (hz : D.Reg z) (hr : ∀ x, IsRegular (z x))
    {b} (s : (T.signalModule q M b).Sections) :
    (∀ y, ∃ w, s y () = (L.projK q b).rawMap z y • w) ↔ s = 0 :=
  ⟨section_zero (M := T.signalModule q M b) (hz.pull _) (fun y => h.corner b y _ (hr _)) (hd b) s,
    by rintro rfl y; exact ⟨0, (smul_zero _).symm⟩⟩

lemma detects_sigma {b} (s : (T.signalModule q M b).Sections) :
    (∀ i y, ∃ w, s y () =
      (L.projK q b).rawMap ((T.σ i).t ^ q.jetLength cost) y • w) ↔ s = 0 := by
  refine ⟨fun g => ?_, by rintro rfl i y; exact ⟨0, (smul_zero _).symm⟩⟩
  let z (i) := (T.σ i).t ^ q.jetLength cost
  have hz : (T.σline q).Reg (∏ i, z i) :=
    LineBundle.reg_prod fun i _ => (T.σ i).reg_t.pow _
  have hr (x) : IsRegular ((∏ i, z i) x) := by
    rw [Finset.prod_apply]
    exact IsRegular.prod fun i _ => ((T.σ i).regular_t x).pow _
  refine (h.detects h.σ hz hr s).mp (fun y => ?_)
  rw [map_prod, Finset.prod_apply]
  have hp (i) (hi : ¬ IsUnit ((L.projK q b).rawMap (z i) y)) :
      L.projK q b y = (T.σ i).point :=
    (T.σ i).eq_point (fun u => hi ((u.pow _).map ((L.projK q b).mapOs y)))
  exact divides_prod _ _ (fun i j hi hj => T.injective ((hp i hi).symm.trans (hp j hj)))
    (fun i => g i y)

private lemma cut {j : ℕ} {ξ : L.B.Line} (e : (T.φ.line ^ j)⁻¹ * ξ = T.negative q) :
    ∃ a : (M.twist (L.moving q (T.negative q))).Hom (M.twist (L.moving q ξ)),
      ModSh.ShortExact a (T.φ.approach q M j ξ).transpose := by
  refine cut_sequence ((T.φ.reg_t.pow j).pull _) (T.φ.travelCut q j)
    (T.φ.approachBC q M j ξ) (fun x => h.regular x _ ((T.φ.regular_t _).pow j)) ?_
  rw [moving, moving, mul_left_comm, ← map_inv, ← map_mul, e]

lemma deficit {r : ℕ}
    (good : ∀ {j} (hj : 0 < j), (T.φ.sliceCode q M hj).Good q (j*r)) :
    letI := L.sourceModule q (T.route q) M
    Module.finrank k (T.outbound q M).S ≤
      Module.finrank k (LinearMap.range (T.φ.deliver q M (T.long_pos q) (T.route q))) +
        T.long q * r := by
  obtain ⟨a,ha⟩ := h.cut (j := T.long q) (ξ := T.route q) (inv_mul_cancel_left ..)
  obtain ⟨b,hb⟩ := h.cut (j := T.short q) (ξ := T.φ.line) rfl
  refine (section_deficit ha (T.φ.travelMap_sp q) hb (T.φ.travelMap_sp q) h.acyclic
    (good (T.long_pos q)).finite (good (T.short_pos q)).finite).trans
    (Nat.add_le_add_left ((good (T.short_pos q)).dim.trans ?_) _)
  rw [short, long, mul_right_comm _ r, mul_assoc T.e (q.padding cost)]
  exact Nat.mul_le_mul_right r (Nat.mul_le_mul_left _ (q.jetLength_ge cost))

theorem interpolate {r : ℕ}
    (good : ∀ {j} (hj : 0 < j), (T.φ.sliceCode q M hj).Good q (j*r)) :
    (T.outbound q M).Agrees q (T.long q * r) (Code.pi (T.inbound q M)) := by
  let := L.sourceModule q (T.route q) M
  refine ⟨_, _, _, T.φ.deliver q M (T.long_pos q) (T.route q),
    LinearMap.pi (fun i => (T.σ i).deliver q M (q.jetLength_pos cost) (T.route q)),
    h.deficit good, fun i v => ?_⟩
  obtain ⟨s,g⟩ := signal q i v
  exact ((g T.φ (T.long_pos q)).trans (h.detects h.φ (T.φ.reg_t.pow _)
      (fun x => (T.φ.regular_t x).pow _) s)).trans
    ((relation_pi q (T.inbound q M) i _).trans <|
      (forall_congr' fun a => g (T.σ a) (q.jetLength_pos cost)).trans (h.detects_sigma s)).symm

lemma app [Extraction] (x : Extractor k q) {r : ℕ}
    (good : ∀ {j} (hj : 0 < j), (T.φ.sliceCode q M hj).Good q (j*r))
    (in_good : ∀ i, (T.inbound q M i).Good q (q.jetLength cost * r))
    {C : Catalog k q.Λ} {v : ℝ}
    (g : ∀ i, App C v (x.out (T.inbound q M i))) :
    App C (v + 1/q.N + 1/q.N) (x.out (T.outbound q M)) := by
  have size : (Code.pi (T.inbound q M)).Good q (T.long q * r) := by
    simpa [long, mul_assoc] using Extraction.pi in_good
  exact (x.app_pi in_good g).near
    (x.agrees (good (T.long_pos q)) size (h.interpolate good)).symm le_rfl

end Ready
end Dilation.Travel
end OAI.AlgebraicGeometry.FunctionFieldBSD
