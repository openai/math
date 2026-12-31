module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Rain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Probe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Adjust
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Lift

/-!
# Harvest

Probing high shell after high shell, we harvest disjoint
bands simultaneously. The prime supply density is exactly
what we need to push a rate on all energy.

This file parametrizes by a contact rule to supply profile
depth on the probe band. General contact law separately.


-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter MeasureTheory NumberField Thin
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]

/-- One step up and to order one, with full credit. -/
def VerticalContact : Prop :=
  ∀ {V : Venue} {L : Type} [Finite L] [Nonempty L]
    {P : Palette} {o : Pole} {s : Raster V L} {y : L → 𝓞 P.F}
    {w : View V} {a b : ℝ} {m : ℕ},
    Clear P.F w.p → w.Tag s P o a b m y →
    ∀ q ∈ inside o (w.p.val*a) (w.p.val*b),
      w.Deep s (w.beam P 1) q (m * log w.p.val) y

/-- Tag all views. -/
def Raw (P : Palette) (o : Pole) (y : L → 𝓞 P.F) (a b : ℝ) (m : ℕ) (s : Raster V L) :=
  ∀ w : View V, w.Tag s P o a b m y


namespace FieldList
variable {N : ℕ}
variable {I : Type} (r : FieldList I) (P : Palette) (o : Pole) (y : L → Fin N → 𝓞 P.F)

def Tagged (s : Raster V L) :=
  ∀ i j, Raw P o (col y j) (r.band i).a (r.band i).b (r.m i) s

/-- Surplus over rate c. -/
def surplus (c : ℝ) (A : Stack V L) (d : Clock) (h : ℝ) :=
  h - c * energy A ⟨d,o⟩ (info y)

variable (T : Teller V) (c : ℝ)

/-- A range can be sprayed. -/
def Sprays (lanes : Finset (Fin N)) (a b η : ℝ) :=
  ∀ ⦃A : Stack V L⦄ ⦃d h⦄, r.Tagged P o y (focus A d) →
    Till T A ⟨d,o⟩ (info y) h →
    ∃ B d' h',
      Till T B ⟨d',o⟩ (info y) h' ∧
      Journey A ⟨d,o⟩ B ⟨d',o⟩ (info y) ∧
      (∀ j ∈ lanes, Raw P o (col y j) a b 1 (focus B d')) ∧
      surplus P o y c B d' h' ≤ surplus P o y c A d h + η

variable (lanes : Finset (Fin N))

lemma sprays_self (a η : ℝ) (he : 0 ≤ η) :
    r.Sprays P o y T c lanes a a η := by
  intro A d h _ k
  exact ⟨_,_,_,k,journey_self,
    fun j _ _ => ⟨k.pin.home.mono (col_le _ j),fun _ q => (q.2.2.not_ge q.2.1.le).elim⟩,
    le_add_of_nonneg_right he⟩

variable [SaveAPI]

lemma Sprays.trans {r : FieldList I} {P : Palette} {lanes : Finset (Fin N)} {o} {y : L → Fin N → 𝓞 P.F} {T : Teller V}
    {c} {a b e η δ : ℝ}
    (h : r.Sprays P o y T c lanes a b η) (k : r.Sprays P o y T c lanes b e δ) :
    r.Sprays P o y T c lanes a e (η+δ) := by
  intro A d h₀ t p
  obtain ⟨_,_,_,q,j,x,s⟩ := h t p
  obtain ⟨_,_,_,v,i,z,w⟩ := k (fun l e => j.keeps.tag (col_le _ e) (t l e)) q
  exact ⟨_,_,_,v,j.trans i,fun e he f => (i.keeps.tag (col_le _ e) (x e he) f).glue (z e he f),by linarith⟩

lemma sprays_one (l : Fin N) (land : P.F ∈ V.fields) (hit : VerticalContact) {η : ℝ} (he : 0 < η) :
    ∀ᶠ a in atTop, ∀ b, a < b → r.Wet P.F a b c →
      r.Sprays P o y T c {l} a b η := by
  obtain ⟨W,hW,small⟩ := small_uniform (fun j : Set.range y => (j.val l : P.F))
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop ((10+W)/η)]
    with a ha big b lt wet A d h t p
  have hb := ha.trans lt
  let k : Kite Unit (Set.range y) := ⟨o,fun _ => ⟨a,b,ha,lt⟩,(),P, fun _ j => j.val l⟩
  have sm : k.Small (fun _ => W) :=
    ⟨fun _ => hW,fun _ j σ => small j (σ.comp P.color.toAlgHom.toRingHom)⟩
  let x := Set.rangeFactorization y
  have eq : info x = info y :=
    Setoid.ext fun _ _ => ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩

  obtain ⟨S,g,gw⟩ := wet
  have bath (n) (hn : n ∈ S) (i) :
      k.Bathed x (View.mk n i) (focus A d) (r.flush n a b) := by
    obtain ⟨cl,j,hj⟩ := g n hn
    rw [r.flush_hit lt hj]
    exact fun _ q hq => hit cl (t j l _) q (inside_weaken hj.1 hj.2 hq)
  rw [← eq] at p
  obtain ⟨B,u,j,z,v⟩ := Till.probe (k := k) (V := V) land p sm S (fun n => r.flush n a b)
    (fun n => r.flush n a b / b)
    (fun _ _ => div_nonneg (r.flush_nonneg ..) hb.le)
    (fun _ _ _ => (div_mul_cancel₀ _ hb.ne').le)
    bath
  rw [eq] at j v
  refine ⟨_,_,_,v,j,by simpa using! z (),?_⟩
  have fee : k.smallFee (fun _ => W) 1 ≤ η := by
    rw [Kite.smallFee,Fintype.sum_unique,one_mul]
    dsimp only [k,Band.breadth]
    have : (10 + W) / a ≤ η := by
      rwa [div_le_iff₀ ha,mul_comm,← div_le_iff₀ he]
    linear_combination this + mul_nonneg (one_div_nonneg.mpr hb.le) hW
  have loss := sub_nonneg.mpr (j.down le_rfl)
  rw [← Finset.sum_div]
  unfold surplus
  linear_combination fee + mul_le_mul_of_nonneg_right ((le_div_iff₀ hb).mpr gw) loss

lemma sprays_wet (land : P.F ∈ V.fields) (hit : VerticalContact) {η : ℝ} (he : 0 < η) :
    ∀ᶠ a in atTop, ∀ b, a < b → r.Wet P.F a b c →
      r.Sprays P o y T c lanes a b η := by
  induction lanes using Finset.induction_on generalizing η with
  | empty =>
    exact .of_forall fun _ _ _ _ _ _ _ _ p =>
      ⟨_,_,_,p,journey_self,by simp,le_add_of_nonneg_right he.le⟩
  | @insert l _ _ ih =>
    filter_upwards [r.sprays_one P o y T c l land hit (half_pos he), ih (half_pos he)]
      with a h k b ab w A d c t p
    obtain ⟨_,_,_,q,j,x,s⟩ := h b ab w t p
    obtain ⟨_,_,_,v,i,z,u⟩ := k b ab w (fun l e => j.keeps.tag (col_le _ e) (t l e)) q
    refine ⟨_,_,_,v,j.trans i,fun e he => ?_,by linarith⟩
    rcases Finset.mem_insert.mp he with rfl|he
    · exact i.keeps.tag (col_le _ e) (x e (by simp))
    exact z e he

lemma sprays_wide (land : P.F ∈ V.fields) {s : ℝ} (hs : 1 < s)
    (hit : VerticalContact) (h : ∀ᶠ t in atTop, r.Wet P.F t (s*t) c) (n : ℕ)
    {η : ℝ} (he : 0 < η) :
    ∀ᶠ t in atTop, r.Sprays P o y T c lanes t (s^n*t) η := by
  induction n generalizing η with
  | zero =>
    simp only [pow_zero,one_mul]
    exact .of_forall fun _ => r.sprays_self P o y T c lanes _ _ he.le
  | succ n ih =>
    have rise : Tendsto (fun t => s*t) atTop atTop :=
      tendsto_id.const_mul_atTop (zero_lt_one.trans hs)
    filter_upwards [rise.eventually (ih (half_pos he)), h,
      r.sprays_wet P o y T c lanes land hit (half_pos he), eventually_gt_atTop 0]
      with t k ht v hp
    rw [pow_succ,mul_assoc, ← add_halves η]
    exact (v _ (lt_mul_of_one_lt_left hp hs) ht).trans k


omit [VerticalSystem] [SaveAPI] [Nonempty L] in
private lemma read (rain : Rain P.F) :
    ∃ p, ∀ j, ReadsOff p (col y j) := by
  obtain ⟨p,h⟩ := rain.read (Function.uncurry y)
  refine ⟨p,fun j σ => ?_⟩
  obtain ⟨z,e,b,d,hd,t⟩ := h σ
  exact ⟨fun l => z (l,j),congrArg (Code.pull · (fun l => (l,j))) e,fun _ => b _,d,hd,fun l => t (l,j)⟩

variable [Fintype I]

theorem harvest (land : P.F ∈ V.fields) (rain : Rain P.F) (hit : VerticalContact)
    {A d h} (g : r.Tagged P o y (focus A d))
    (t : Till T A ⟨d,o⟩ (info y) h) :
    r.rate P.F * energy A ⟨d,o⟩ (info y) ≤ h := by
  obtain ⟨p,hp⟩ := read P y rain
  have ten : Tendsto (fun v => v * energy A ⟨d,o⟩ (info y)) (𝓝[<] (r.rate P.F))
      (𝓝 (r.rate P.F * energy A ⟨d,o⟩ (info y))) :=
    (tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto ten
  filter_upwards [self_mem_nhdsWithin] with v hv
  obtain ⟨s,hs,k⟩ := r.wet rain hv
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (p.val : ℝ) hs
  apply le_of_forall_pos_le_add
  intro η he
  obtain ⟨a,z,ha⟩ := ((r.sprays_wide P o y T v Finset.univ land hs hit k n he).and (eventually_gt_atTop 0)).exists
  obtain ⟨B,e,j,u,_,tag,q⟩ := z g t
  have cost0 : energy B ⟨e,o⟩ (info y) = 0 := by
    apply u.exhaust p
    intro i
    rw [info_col]
    apply View.Quiet.iSup
    intro l
    let w := View.mk p i
    have tag := tag l (Finset.mem_univ l) w
    obtain ⟨x,eq,box,r,hr,err⟩ := hp l (w.emb P)
    have home : w.Home (focus B e) (info x) := eq ▸ tag.home
    have shell := tag.weaken le_rfl
      (mul_le_mul_of_nonneg_right hn.le ha.le) le_rfl
    rw [eq]
    exact (shell.roll home 1 (fun v => by rw [one_mul]; exact (err v).symm)).quiet ha hr box
  unfold surplus at q
  rw [cost0] at q
  linarith [u.nonneg]

end FieldList


variable [SaveAPI]
open Ridge

lemma Leaf.Has.harvest {r : Leaf} {T : Teller V} {Y} (hy : r.Has T Y)
    (land : r.P.F ∈ V.fields)
    (ha : 0 < r.a) (hab : r.a < r.b) (rain : Rain r.P.F) (hit : VerticalContact) :
    r.m * (1/r.a - 1/r.b) * Y.entropy / r.P.d ≤ Y.height := by
  let f : FieldList Unit :=
    ⟨fun _ => ⟨r.a,r.b,ha,hab⟩,fun _ => r.m,by rintro ⟨⟩ ⟨⟩ h; exact (h rfl).elim⟩
  apply le_of_mul_le_mul_right _ r.C.arch_pos
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n,pos,_,_,_,_,y,w,p⟩ := hy.unpack he
  have k := f.harvest r.P r.o y T land rain hit (fun _ l _ => w.tag _ l) p.till
  rw [p.singleton_energy, FieldList.rate, Fintype.sum_unique] at k
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  exact le_trans (le_of_eq (by dsimp [f,Band.breadth,Grid.d]; ring)) k

lemma Teller.harvest (T : Teller V) (P : Palette) (o : Pole)
    (land : P.F ∈ V.fields)
    (rain : Rain P.F) (hit : VerticalContact)
    {l h m a b N} (hv : Valid l h m a b N) {Y} (hy : T.pack P o l h m a b N Y) :
    m * (1/a - 1/b) * Y.entropy / P.d ≤ Y.height :=
  (hy hv.sector).harvest land hv.start hv.band rain hit


end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
