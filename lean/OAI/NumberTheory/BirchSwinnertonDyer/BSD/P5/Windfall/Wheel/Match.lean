module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio.Proof
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.LoopRatio
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Patch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Killed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone.ZoneSlice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOver.PlaceOverCompact

/-! # Splitting the sensor contact and applying incidence a second time -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul
open scoped SharedCat.Cut

open WeilGroup TopologicalSpace

def turnover (f : Swoop) (k : GQ) : GQ :=
  k * (ratPlace f.p).arithFrob ^ f.n * k⁻¹

structure Reads {T : Type} [Group T] (p : Nat.Primes) (c : GQ →* T) : Prop where
  lvl : ∃ F : Level, Function.FactorsThrough c F.res
  clear (w : WeilGroup p) : w.deg = 0 → c (deck w).g = 1

def Hue {T : Type} [Group T] (c : GQ →* T) (e : Cut Seam) (r : T) : Prop :=
  ∀ z, 0 < e.val z → c z.g = r

variable {f : Swoop} {T : Type} [Group T] {c : GQ →* T} {r : T}

private lemma deck_turn (h : Reads f.p c) (k : GQ) (w : WeilGroup f.p) (hw : w.deg = f.n) :
    c (k * (deck w).g * k⁻¹) = c (turnover f k) := by
  have e := h.clear ((frob f.p ^ f.n)⁻¹ * w) (by simp [hw])
  simp at e
  unfold turnover
  simp
  exact (inv_mul_eq_one.mp e).symm

private lemma rev_pos {e : Cut Seam} {z} (h : 0 < (revCut e).val z) : 0 < e.val z⁻¹ := by
  have eqn : (revCut e).val z = (Real.exp z.t)⁻¹ * e.val z⁻¹ := Profile.transpose_apply ..
  rw [eqn] at h
  exact pos_of_mul_pos_right h (by positivity)

private lemma red_contact (h : Reads f.p c)
    (u v : TimeAxis) (hu : 0 < (revCut f.E).val u) (hv : 0 < (revCut f.E).val v)
    (q : Phase f.p) (he : u • q = v • q) : c u.g = c v.g := by
  have ht := f.span _ _ (rev_pos hv) (rev_pos hu)
  simp at ht
  obtain ⟨z,w,e,d⟩ := Ratio.deck_contact 0 (by simpa [Phase.period,sub_eq_add_neg,add_comm] using ht) q he
  have hit := congrArg (fun t : TimeAxis => c t.g) e
  simp only [TimeType.mul_g,map_mul,h.clear w d,mul_one] at hit
  exact mul_right_cancel hit

private lemma blue_sector (h : Reads f.p c) (v : PlaceOver (.finite f.p)) :
    ∃ (k : GQ) (U : Clopens (PlaceOver (.finite f.p))), v ∈ U ∧
    ∀ e ≤ revCut f.E, ∀ r, Hue c e r →
      ∃ g ≤ f.G, Hue c g (c (turnover f k) * r⁻¹) ∧
        Incidence.Bounds f.p U (revCut e) g f.a := by
  classical
  obtain ⟨F,hF⟩ := h.lvl
  obtain ⟨q,rfl⟩ := Phase.place_surjective v
  refine ⟨q.rep.g,WZone.fiberPin F _ _,(WZone.mem_fiberPin ..).mpr (Phase.place_rep q F),?_⟩
  intro e he r hr
  obtain ⟨g,hg⟩ := Ratio.Palette.shutter h.lvl f.G (· = c (turnover f q.rep.g) * r⁻¹)
  have le : revCut e ≤ f.E := by simpa using WZone.revCut_mono he
  refine ⟨g,fun z => ?_,fun z => ?_,?_⟩
  · rw [hg]
    split
    · exact le_rfl
    · exact f.G.2 z
  · rw [hg]; split
    · exact fun _ => ‹_›
    · simp
  intro v hv
  refine ⟨F,_,(WZone.mem_fiberPin ..).mp hv,Incidence.full_coset f.n ?_⟩
  intro ψ hψ x y hx t hey
  rw [FPlace.frobCoset_smul,← Phase.color_origin] at hψ
  obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := hψ
  have turn : c y.g = c (turnover f q.rep.g) * r⁻¹ := by
    have hu := hr _ (rev_pos hx)
    rw [← deck_turn h _ w hw,← hu,TimeType.inv_g,map_inv,inv_inv,← map_mul]
    apply hF
    simp [hey,MulAut.conj_apply]
  rw [hg, ite_eq_left turn]
  apply le_trans _ (f.thick x y (hx.trans_le (le x)) t)
  have : (0 : ℝ) < f.p := by exact_mod_cast f.p.property.pos
  gcongr
  exact le x

variable {R : Realization} [R.World] {ℓ : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R ℓ I} {ps : List (Cut (STw ℓ I))}
variable {x y : I}
variable {w : Wrd I} {d : STw ℓ I} {z : Sat (S.slot w ps) (S.slot w ps) d}

def Dark (z : Sat (S.slot w ps) (S.slot w ps) d) (a : Cut (STw ℓ I)) : Prop :=
  ∀ qs (hq : S.Restr ps qs), S.Killed qs a → z.descend (hq w) (hq w) = 0

variable {a b : Cut (STw ℓ I)}

private lemma Dark.stop (h : Dark z a) (k : S.Killed ps a) : z = 0 := by
  simpa only [Sat.descend_self] using h ps (S.restr_self _) k

private lemma Dark.down (h : Dark z a) (le : b ≤ a) : Dark z b :=
  fun _ r k => h _ r fun _ => (k _).mono le

private lemma Dark.join (ha : Dark z a) (hb : Dark z b)
    (u : ∀ qs, S.Restr ps qs → S.Killed qs a → QSlot.Reg (S.slot w qs) b) :
    Dark z (a+b) := by
  intro qs hq k
  have step {c : Cut (STw ℓ I)} : S.Restr ps (c :: qs) :=
    hq.trans fun _ => Ratio.consMore qs _
  have first {c : Cut (STw ℓ I)} : S.Killed (c :: qs) c := S.killed (by simp)
  apply Ratio.detect _ _ (k w) (u _ step first)
  · rw [Sat.descend_descend,Sat.descend_zero]
    exact ha _ step first
  · rw [Sat.descend_descend,Sat.descend_zero]
    exact hb _ step first

open Incidence

abbrev stripe (f : Swoop) (ℓ : Nat.Primes) (x : I) :=
  STw.ordPin ℓ x (Ratio.pp f.p f.a)

private lemma local_pin (pin : S.Killed ps (stripe f ℓ x))
    (loc : ∀ v : PlaceOver (.finite f.p), ∃ U, v ∈ U ∧ Dark z (STw.ordPin ℓ x (wedge f.a U))) :
    z = 0 := by
  let g (U : Clopens (PlaceOver (.finite f.p))) := Dark z (STw.ordPin ℓ x (wedge f.a U))
  have down : Antitone g :=
    fun _ _ le h => Dark.down h ((STw.ordPin ..).monotone' (wedge_mono _ le))
  have top : wedge f.a ⊤ = Ratio.pp f.p f.a := Subtype.ext (by simp [wedge]; rfl)
  rw [stripe, ← top] at pin
  have := PlaceOver.compactSpace (.finite f.p)
  refine Dark.stop (clopen_cover g ?_ (@down) ?_ ⊤ (fun v _ => loc v)) pin
  · obtain ⟨_,_,h⟩ := loc (PlaceOver.origin _)
    exact down bot_le h
  · intro U V hu hv
    obtain ⟨e,t⟩ := split_off f.a U V
    have eq : wedge f.a (U ⊔ V) = wedge f.a U + wedge f.a (V \ U) := Subtype.ext e
    unfold g
    rw [eq,map_add]
    exact Dark.join hu (down sdiff_le hv) (fun _ _ k => (Ratio.unit_pin (fun i => (t i).symm) k _).reg)


open LegTwist

lemma test_matched [Finite T] (h : Reads f.p c)
    (ne : x ≠ y) (pin : S.Killed ps (stripe f ℓ x))
    (red : S.Killed ps (edgeCut y x (revCut f.E)))
    (test : ∀ qs (hq : S.Restr ps qs),
      ∀ e ≤ revCut f.E, ∀ g ≤ f.G, ∀ k r,
        Hue c e r → Hue c g (c (turnover f k) * r⁻¹) →
        S.Killed qs (edgeCut y x e) → S.Killed qs (edgeCut x y g) →
        z.descend (hq w) (hq w) = 0) :
    z = 0 := by
  apply local_pin pin
  intro v
  obtain ⟨k,U,hv,jump⟩ := blue_sector h v
  refine ⟨U,hv,?_⟩
  intro qs hq wedge
  refine Dark.stop ?_ (red.res hq)
  refine Ratio.Palette.split h.lvl (red_contact h)
    (P := fun e => Dark _ (edgeCut y x e)) ?_ ?_
  · intro e he r hr rs ht kr
    rw [Sat.descend_descend]
    obtain ⟨g,hg,hue,wide⟩ := jump e he r hr
    apply test _ (hq.trans ht) e he g hg k r hr hue kr
    have le : revCut e ≤ f.E := by simpa using WZone.revCut_mono he
    exact (S.killed_bounds_sector ne f.p (revCut e) g
      (Ratio.compact_smaller f.compact_E le)
      (Ratio.compact_smaller f.compact_G hg)
      f.a U (Incidence.wedge f.a U) rfl wide).res (by simp [kr,wedge.res ht])
  · intro a b le cold ha hb
    rw [Ratio.edge_add]
    apply ha.join hb
    intro rs ht kr
    have ce : (revCut f.E).val.Compact := f.compact_E.transpose
    exact (cold.unit
      (Ratio.compact_smaller ce (le_self_add.trans le))
      (Ratio.compact_smaller ce (le_add_self.trans le))
      ne (pin.res (hq.trans ht)) kr _).reg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
