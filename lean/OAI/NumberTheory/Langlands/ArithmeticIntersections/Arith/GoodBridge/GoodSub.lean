module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Good transport of good subobjects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodBridge
open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {m : GoodModel p} {A B C D : ∀ i, (R i).C} {X Y Z W : S.C}

variable (a : GoodBridge m A X) (b : GoodBridge m B Y) (c : GoodBridge m C Z)

/-- Transport of a subobject family. Requires goodness for the results below;
in particular always works on torsion objects. -/
def sub (V : ∀ i, Sb (A i)) : Sb X :=
  open Classical in
  if h : Good U (fun i => (V i).obj) then
    ((m.bridge h).mor a (fun i => (V i).incl)).range
  else ⊥

variable {V V' : ∀ i, Sb (A i)}

theorem sub_good (h : Good U (fun i => (V i).obj)) :
    a.sub V = ((m.bridge h).mor a (fun i => (V i).incl)).range :=
  dite_eq_left h

theorem tendsto_deg_sub (h : Good U (fun i => (V i).obj)) :
    Tendsto (fun i => (R i).deg (V i).obj) U.f (𝓝 (S.deg (a.sub V).obj)) := by
  have f := (m.bridge h).mor_monic a (f := fun i => (V i).incl) (.of_forall fun _ => Sb.incl_monic _)
  rw [a.sub_good h, ← S.deg_iso (f.iso (Sb.incl_monic _) (Sb.range_incl _).symm)]
  exact (m.bridge h).deg

private theorem stable (_m : GoodModel p) : GoodStable U R := by
  have := p.coherent_src
  exact goodStable _ _


include a in
theorem good_quot (h : Good U (fun i => (V i).obj)) : Good U (fun i => (V i).quot) :=
  (stable m).coker h a.good (.of_forall fun i => ⟨_,_,(V i).short⟩)

theorem sub_quot (h : Good U (fun i => (V i).obj)) :
    a.sub V = (a.mor (m.bridge (a.good_quot h)) (fun i => (V i).proj)).ker := by
  rw [a.sub_good h]
  exact (mor_short _ _ _ <| .of_forall fun i => (V i).short).exact.range

theorem mor_left {f : ∀ i, Mor (A i) (B i)} {g : ∀ i, Mor (B i) (C i)}
    (h : ∀ᶠ i in U.f, (f i).Monic ∧ ExactA (f i) (g i)) :
    ExactA (a.mor b f) (b.mor c g) := by
  have hg : ∀ᶠ i in U.f, ShortExactA (f i) (g i).factor := by
    filter_upwards [h] with i hi
    refine ⟨hi.1,ExactA.iff_range.mpr ?_, (g i).short_factor.epic⟩
    rw [hi.2.range, ← (g i).range.incl_monic.ker_seq (g i).factor, Mor.factor_incl]
  have hr := (stable m).coker a.good b.good (hg.mono fun _ hi => ⟨_,_,hi⟩)
  have hs := a.mor_short b (m.bridge hr) hg
  have hi := (m.bridge hr).mor_monic c (f := fun i => (g i).range.incl)
    (.of_forall fun _ => Sb.incl_monic _)
  rw [ExactA.iff_range, hs.exact.range, ← hi.ker_seq, ← mor_seq]
  simp


theorem sub_eq_ker (h : Good U (fun i => (V i).obj)) {f : ∀ i, Mor (A i) (B i)}
    (he : ∀ᶠ i in U.f, V i = (f i).ker) :
    a.sub V = (a.mor b f).ker := by
  rw [a.sub_good h]
  exact (mor_left _ _ _ <| he.mono fun i hi =>
    ⟨Sb.incl_monic _,ExactA.iff_range.mpr ((Sb.range_incl _).trans hi)⟩).range

theorem sub_pull_good (f : ∀ i, Mor (A i) (B i)) {V : ∀ i, Sb (B i)}
    (h : Good U (fun i => (V i).obj)) (hp : Good U (fun i => ((f i).pull (V i)).obj)) :
    a.sub (fun i => (f i).pull (V i)) = (a.mor b f).pull (b.sub V) := by
  rw [b.sub_quot h, ← Mor.ker_seq, ← mor_seq]
  exact sub_eq_ker _ _ hp (.of_forall fun i => by rw [Mor.ker_seq,Sb.ker_proj])

theorem sub_monic (h : Good U (fun i => (V i).obj)) {f : ∀ i, Mor (B i) (A i)}
    (he : ∀ᶠ i in U.f, (f i).Monic ∧ (f i).range = V i) :
    a.sub V = (b.mor a f).range := by
  rw [a.sub_quot h]
  symm
  exact (mor_left _ _ _ <| he.mono fun i hi =>
    ⟨hi.1,ExactA.iff_range.mpr (hi.2.trans (Sb.ker_proj _).symm)⟩).range

theorem sub_image (h : Good U (fun i => (V i).obj)) {f : ∀ i, Mor (B i) (A i)}
    (hk : Good U (fun i => (f i).ker.obj)) (he : ∀ᶠ i in U.f, V i = (f i).range) :
    a.sub V = (b.mor a f).range := by
  have hr := (stable m).coker hk b.good (.of_forall fun i => ⟨_,_,(f i).short_factor⟩)
  let c := m.bridge hr
  have hf := (mor_short (m.bridge hk) b c (.of_forall fun i => (f i).short_factor)).epic
  rw [a.sub_monic c h (he.mono fun i hi => ⟨(f i).range.incl_monic,(Sb.range_incl _).trans hi.symm⟩),
    ← hf.range_seq, ← mor_seq]
  simp

/-- Eventually torsion in the family. -/
def Tor (_a : GoodBridge m A X) : Prop := ∀ᶠ i in U.f, IsTorsion (A i)

namespace Tor

variable {a b}

theorem torsion (h : a.Tor) : IsTorsion X :=
  S.rk_eq_zero.mp (tendsto_nhds_unique a.rank
    (tendsto_const_nhds.congr' (h.mono fun _ hi => ((R _).rk_eq_zero.mpr hi).symm)))

theorem bip (h : a.Tor) (k : b.Tor) : (a.bip b).Tor := by
  filter_upwards [h,k] with i hi ki
  infer_instance

theorem tensor_left (h : a.Tor) (b : GoodBridge m B Y) : (b.tensor a).Tor := by
  filter_upwards [h] with i hi
  infer_instance

theorem tensor_right (h : a.Tor) (b : GoodBridge m B Y) : (a.tensor b).Tor := by
  filter_upwards [h] with i hi
  infer_instance

theorem good (h : a.Tor) (V : ∀ i, Sb (A i)) :
    Good U (fun i => (V i).obj) :=
  (stable m).tor_sub a.good (h.mono fun _ _hi => ⟨inferInstance,_,Sb.incl_monic _⟩)

theorem sub_tor (h : a.Tor) (V : ∀ i, Sb (A i)) : (m.bridge (h.good V)).Tor := by
  filter_upwards [h] with i hi
  infer_instance

theorem sub_ker (h : a.Tor) (b : GoodBridge m B Y) (f : ∀ i, Mor (A i) (B i)) :
    a.sub (fun i => (f i).ker) = (a.mor b f).ker :=
  sub_eq_ker _ _ (h.good _) (.of_forall fun _ => rfl)


theorem sub_pull (h : a.Tor) (k : b.Tor) (f : ∀ i, Mor (A i) (B i)) (V : ∀ i, Sb (B i)) :
    a.sub (fun i => (f i).pull (V i)) = (a.mor b f).pull (b.sub V) :=
  sub_pull_good _ _ _ (k.good _) (h.good _)

theorem sub_range (h : a.Tor) (k : b.Tor) (f : ∀ i, Mor (A i) (B i)) :
    b.sub (fun i => (f i).range) = (a.mor b f).range :=
  sub_image _ _ (k.good _) (h.good _) (.of_forall fun _ => rfl)

theorem sub_push (h : a.Tor) (k : b.Tor) (f : ∀ i, Mor (A i) (B i)) (V : ∀ i, Sb (A i)) :
    b.sub (fun i => (f i).push (V i)) = (a.mor b f).push (a.sub V) := by
  rw [a.sub_good (h.good V), ← Mor.range_seq, ← mor_seq, ← (h.sub_tor V).sub_range k]
  simp [Mor.range_seq]

theorem sub_bot (h : a.Tor) : a.sub (fun _ => ⊥) = ⊥ := by
  simpa [mor_zero] using h.sub_range h (fun _ => 0)

theorem sub_top (h : a.Tor) : a.sub (fun _ => ⊤) = ⊤ := by
  simpa [mor_zero] using h.sub_ker a (fun _ => 0)

theorem sub_inf (h : a.Tor) (V V' : ∀ i, Sb (A i)) :
    a.sub (fun i => V i ⊓ V' i) = a.sub V ⊓ a.sub V' := by
  rw [a.sub_quot (h.good V),a.sub_quot (h.good V'), ← bip.ker_lift, ← mor_lift, ← h.sub_ker]
  simp [bip.ker_lift]

theorem sub_sup (h : a.Tor) (V V' : ∀ i, Sb (A i)) :
    a.sub (fun i => V i ⊔ V' i) = a.sub V ⊔ a.sub V' := by
  rw [a.sub_good (h.good V),a.sub_good (h.good V'), ← bip.range_desc, ← mor_desc,
    ← ((h.sub_tor V).bip (h.sub_tor V')).sub_range h]
  simp [bip.range_desc]

theorem sub_prod (h : a.Tor) (k : b.Tor) (V : ∀ i, Sb (A i)) (W : ∀ i, Sb (B i)) :
    (a.bip b).sub (fun i => (V i).prod (W i)) = (a.sub V).prod (b.sub W) := by
  have x := (h.bip k).sub_pull h (fun _ => bip.fst) V
  have y := (h.bip k).sub_pull k (fun _ => bip.snd) W
  rw [mor_fst] at x
  rw [mor_snd] at y
  rw [Sb.prod, ← x, ← y, ← (h.bip k).sub_inf]
  rfl

theorem sub_congr (h : a.Tor) (he : ∀ᶠ i in U.f, V i = V' i) : a.sub V = a.sub V' := by
  rw [a.sub_quot (h.good V')]
  exact sub_eq_ker _ _ (h.good V) (he.mono fun _ hi => hi.trans (Sb.ker_proj _).symm)

theorem sub_tensor (h : a.Tor) (k : b.Tor) (V : ∀ i, Sb (A i)) (W : ∀ i, Sb (B i)) :
    (a.tensor b).sub (fun i => (V i).tensor (W i)) = (a.sub V).tensor (b.sub W) := by
  rw [a.sub_good (h.good V), b.sub_good (k.good W), ← Mor.range_tensor, ← mor_tMap,
    ← ((h.sub_tor V).tensor_right _).sub_range (h.tensor_right _)]
  rfl

theorem sub_graph (h : a.Tor) (k : b.Tor) (f : ∀ i, Mor (A i) (B i)) :
    (a.bip b).sub (fun i => (f i).graph) = (a.mor b f).graph := by
  simpa only [bip.range_graph, mor_lift, mor_aid] using h.sub_range (h.bip k)
    (fun i => bip.lift (aid _) (f i))

theorem sub_left (h : a.Tor) (b : GoodBridge m B Y) (V : ∀ i, Sb (A i)) :
    (b.tensor a).sub (fun i => (tLeft (B i)).sub (V i)) = (tLeft Y).sub (a.sub V) := by
  have x := ((h.sub_tor V).tensor_left b).sub_range (h.tensor_left b)
    (fun i => aid _ ⊗ₐ (V i).incl)
  rw [mor_tMap, mor_aid, Mor.range_tensor, ← a.sub_good, Mor.range_aid,Sb.top_tensor] at x
  exact x

theorem sub_right (h : a.Tor) (b : GoodBridge m B Y) (V : ∀ i, Sb (A i)) :
    (a.tensor b).sub (fun i => (tRight (B i)).sub (V i)) = (tRight Y).sub (a.sub V) := by
  have x := ((h.sub_tor V).tensor_right b).sub_range (h.tensor_right b)
    (fun i => (V i).incl ⊗ₐ aid _)
  rw [mor_tMap, mor_aid, Mor.range_tensor, ← a.sub_good, Mor.range_aid,Sb.tensor_top] at x
  exact x

end Tor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodBridge
