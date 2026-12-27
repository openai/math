module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.StaminaImpl.Hull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Bearings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightWeight


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.StaminaImpl
open _root_.CategoryTheory CategoryTheory Limits
open P2 P3 SharedCat Sense

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable (S : Sense R p I) (x : Wrd I) (L : Link I)

def rates (p : Nat.Primes) : Rates where
  weight := Letter.mean p
  bound _ := Letter.abs_mean_le_poleHeight ..

local notation "ι" => singleRail (I := I) p
local notation "A" => price S (rates p)

abbrev q (p : Nat.Primes) (pins : I → Cut Pole) (i : I) :=
  (singleRail p).cut (line pins i)

section
variable [Fintype I] [LinearOrder I]

/-- Axes to pin. -/
def axes (t : Finset I) : List I := tᶜ.toList

variable {pins : I → Cut Pole} {D : OrdTw I} {U : Set I} {t : Finset I}

def factor (D : OrdTw I) (U : Set I) :=
  ∏ᶠ i ∈ Uᶜ, (2 * D.width i)

lemma factor_eq (D : OrdTw I) (t : Finset I) :
    factor D t = ∏ i ∈ tᶜ, (2 * D.width i) := by
  rw [factor,← Finset.coe_compl]
  exact finprod_mem_coe_finset ..

lemma pruning (b : Ballast (↑t) D pins) :
    Pruning ((axes t).map (q p pins)) t (factor D t) ∧ 0 ≤ factor D t := by
  rw [factor_eq]
  have w i : q p pins i = LegTwist.pinCut i (mark p (pins i)) := cut_pin ..
  constructor
  · rw [Finset.prod_congr (g := fun i => Pruning.charge i (q p pins i)) rfl
        (fun i hi => by rw [w,Pruning.charge_pin,mark_mass,b i (Finset.mem_compl.mp hi)])]
    exact Pruning.box (b := true) _ (Finset.nodup_toList _) (by simp)
      _ (fun i _ => by rw [w]; exact .pin _)
  · refine Finset.prod_nonneg fun i hi => ?_
    rw [← b i (Finset.mem_compl.mp hi)]
    exact map_nonneg _ (pins i).2

abbrev box (t : Finset I) (D : OrdTw I) (Z : Sh I (STw p I) (Obj S.P)) (f : STw p I → ℝ) :=
  ∃ ps, Pruning ps t (factor D t) ∧ 0 ≤ factor D t ∧
    S.len ((Γ Z).obj (ι D)) ≤ ENNReal.ofReal (diff ps f (ι D))

local instance {C : Type*} [Category* C] [Abelian C] (L : Len C ENNReal) :
    (LocalLen.finite L).ok.IsClosedUnderExtensions :=
  inferInstanceAs L.finite.IsClosedUnderExtensions

variable {S x} {Z : Sh I (STw p I) (Obj S.P)}

lemma boxing {f : STw p I → ℝ} (credit : Credit S.eye Z f)
    (h : Trim U ∅ (safe x) D) (ht : U ⊆ ↑t)
    (pure : ∀ {s D'}, Trim U s (safe x) D' → Disjoint s U →
      Cage.Pure ((RΓ Z).obj (ι D')) s.ncard) :
    box S t D Z f := by
  obtain ⟨pins,b⟩ := h.ballast (safe_nn x)
  obtain ⟨pr,nn⟩ := pruning (p := p) (t := t)
    (show Ballast (↑t) D pins from fun i hi => b i (fun e => hi (ht e)))
  refine ⟨_,pr,nn,Cage.cost ?_ credit⟩
  intro vs hv
  have nd : vs.Nodup := (Finset.nodup_toList _).sublist hv
  have hd : Disjoint {i | i ∈ vs} U := by
    refine Set.disjoint_left.mpr fun i hi hu => ?_
    have : i ∉ t := by simpa [axes] using hv.subset (show i ∈ vs from hi)
    exact this (ht hu)
  have hc : {i | i ∈ vs}.ncard = vs.length := by
    rw [show {i | i ∈ vs} = (↑vs.toFinset : Set I) by ext; simp,
        Set.ncard_coe_finset,List.toFinset_card_of_nodup nd]
  rw [zero_add]
  have a := pure (h.pin b nd) hd
  rw [hc,(ι).sub,map_list_sum,List.map_map] at a
  exact a

variable (S x)

/-- Euler length before imposing cuts. -/
def χ : STw p I → ℝ := (S.eyeStats x).euler []

lemma credit : Credit S.eye (S.X x) (χ S x) :=
  Credit.initial (S.eye_quoted_ite x).works

lemma diff_euler (ps d) :
    diff ps (χ S x) d = (S.stats S.eye x).euler ps d :=
  ((credit S x).slot ps d).symm

variable {w ε : ℝ}

lemma thin (hw : D.WideWith (safe x)) (i : I) (hi : (A x).wd D i ≤ 4 * ε * w) :
    S.len ((Γ (S.X x)).obj (ι D)) ≤
      ENNReal.ofReal (ε*w * (4 * (A x).box D {i})) := by
  obtain ⟨ps,pr,nn,l⟩ := boxing (t := {i}) (credit S x) (.of_wide hw)
    (Set.empty_subset _) (fun h _ => h.pure S)
  refine l.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [diff_euler,(S.eye_quoted_ite x).rr_singleton pr,width_rail,leg_rail,WW.bias_zero,
    ← Nat.card_eq_fintype_card,Finset.coe_singleton]
  rw [Finset.coe_singleton] at nn
  refine (mul_le_mul_of_nonneg_left hi (mul_nonneg (A x).nonneg nn)).trans ?_
  change (A x).box D {i} * _ ≤ _
  exact le_of_eq (by ring)

/-- Euler length for the edge slot. -/
def edgeχ : STw p I → ℝ :=
  χ S x - fun d => χ S x (d - ((ι).cut L.cut).val)

lemma edge_credit : Credit S.eye (L.slot ι (S.X x)) (edgeχ S x L) :=
  Credit.right (S.reg x ((ι).cut L.cut)).ses ((credit S x).back _) (credit S x)

variable {ps : List (Cut (STw p I))} {m : ℝ}

lemma edge_strip (pr : Pruning ps {L.x,L.y} m) (D : OrdTw I) :
    diff ps (edgeχ S x L) (ι D) = (A x).c * m *
      strip L.s.val (D.seam L.x L.y) ((A x).wd D L.x) ((A x).wd D L.y) := by
  have corner (E : OrdTw I) :
      diff ps (χ S x) (ι E) = (A x).c * m *
        area (E.seam L.x L.y) ((A x).wd E L.x) ((A x).wd E L.y) := by
    rw [diff_euler,(S.eye_quoted_ite x).rr_pair L.ne pr,width_rail,leg_rail,WW.bias_zero,
      seam_rail,← Nat.card_eq_fintype_card]
    rfl
  rw [edgeχ,map_sub,Pi.sub_apply,corner]
  simp only [sub_eq_add_neg (b := ((ι).cut L.cut).val)]
  rw [diff_translate,← sub_eq_add_neg]
  change _ - diff ps (χ S x) (ι D - (ι).lin L.cut.val) = _
  rw [← (ι).sub,corner,strip,mul_sub,Charge.wd_sub,Charge.wd_sub]
  simp [Link.cut,L.ne]

variable {S x L} {y : Wrd I} {e : OrdTw I}
  {f : Sat (L.slot (singleRail p) (S.X x)) (L.slot (singleRail p) (S.X y)) ((singleRail p).lin e)}
  {g : Sat.translate ((singleRail p).lin e) ⋙ L.slot (singleRail p) (S.X y) ⟶ Z}

lemma turn (seq : IsSES f.asNat g)
    (spin : Spin w ε L (A x) (A y) e)
    (hx : ReadsIso ι f L.x) (hy : ReadsIso ι f L.y)
    (hw : L.Outside (safe x) D) :
    S.len ((Γ Z).obj (ι D)) ≤ ENNReal.ofReal
      (ε*w * (yaw L (A x) (A y) * (A x).box D L.ends)) := by
  have cr := Credit.right seq (edge_credit S x L) ((edge_credit S y L).translate _)
  have coe : (({L.x,L.y} : Finset I) : Set I) = L.ends := by simp
  obtain ⟨ps,pr,nn,l⟩ := boxing cr (.of_outside hw) coe.ge (fun h =>
    cokernel_pure seq hx hy h (h.fee spin.fee spin.transfer.outside))
  refine l.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [coe] at nn pr
  rw [map_sub,Pi.sub_apply,diff_translate,← (ι).add,edge_strip S y L pr,
    edge_strip S x L pr,← spin.transfer.coeff,← mul_sub]
  refine (mul_le_mul_of_nonneg_left (spin.transfer.change spin.fee spin.flash spin.small D)
    (mul_nonneg (A x).nonneg nn)).trans ?_
  change (A x).box D L.ends * (ε*w * yaw L (A x) (A y)) ≤ _
  exact le_of_eq (by ring)

end

public theorem stamina [Finite I] [LinearOrder I] : ∃ r : Rates, Scale S r := by
  let := Fintype.ofFinite I
  refine ⟨rates p, fun x => thin S x, ?_⟩
  intro x y L w ε D e f spin hx hy hw
  have := mono hx
  let seq := IsSES.cokernel f.asNat
  have bill := sections_bill (sections I _) (seq.app (ι D)) S.len
  have bound := turn seq spin hx hy hw
  refine ⟨?_,bill.trans bound⟩
  change Mono ((sections I _).map (f.asNat.app (ι D)))
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.StaminaImpl
