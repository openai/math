module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.RackLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Roll

/-!
# Frame ultralimit of racks with varying tray
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Filter hiding map_bot map_top map_sup map_inf
open _root_.Topology LocalLaw

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    {ι I : Type} [Fintype I]

structure Film (U : UFrame ι) {T : ι → Tray K I} {w : Shape I}
    (R : ∀ n, Rack (T n) w)
    extends Roll U (fun n => (R n).Out) (fun n => w.vol / (T n).rate)

namespace Film

variable {U : UFrame ι} {T : ι → Tray K I} {w : Shape I}

def get [HasRoll] (U : UFrame ι) [U.CI] (R : ∀ n, Rack (T n) w) :
    Film U R where
  toRoll :=
    (HasRoll.exists_roll U (fun n => (R n).Out) (fun n => w.vol / (T n).rate) w.vol
      (fun n => div_pos w.vol_pos (T n).rate_pos) (fun n => (R n).zero)
      (fun n => by rw [Rack.rate, div_mul_cancel₀ _ (T n).rate_pos.ne'])).some

variable {R : ∀ n, Rack (T n) w} (X : Film U R)

lemma frac (x) :
    Tendsto (fun n => rk (x n) / (T n).rate) U.f (𝓝 (rk (X.cls x) / w.vol)) := by
  refine ((X.limit x).div_const _).congr' (.of_forall fun n => ?_)
  dsimp only
  field_simp [w.vol_pos.ne']

lemma eq_frac (x) (z : ℝ)
    (h : ∀ᶠ n in U.f, rk (x n) / (T n).rate = z) :
    rk (X.cls x) / w.vol = z :=
  tendsto_nhds_unique_of_eventuallyEq (X.frac x) tendsto_const_nhds h

lemma unit : rk (⊤ : X.L) = w.vol := by
  rw [← div_eq_one_iff_eq w.vol_pos.ne', X.top_cls]
  exact X.eq_frac _ _ (.of_forall fun n => by
    rw [Rack.rate,div_self (T n).rate_pos.ne'])

def axis (i : I) (t : ℝ) := X.cls fun n => (R n).ax i t

def frame : Frame w where
  L := X.L
  rk_top := X.unit
  axis := X.axis
  mono i _ _ h := X.mono (.of_forall fun n => (R n).mono_ax _ h)
  rk_axis i t := by
    have e : rk (X.axis i t) / w.vol = min (max t 0) (w i) / w i :=
      X.eq_frac _ _ (.of_forall fun n => by
        rw [Rack.rk_ax,mul_div_cancel_left₀ _ (T n).rate_pos.ne'])
    rw [(div_eq_iff w.vol_pos.ne').mp e]; ring

def spare (c : ∀ n, (T n).C) (hc : ∀ n, c n ∉ Set.range (T n).c) (i : I)
    (A : Light K) :=
  X.cls fun n => (R n).spare (hc n) i A

/-- Operator named by a possibly absent switch. -/
def step (d : ∀ n, Option (T n).D) :=
  X.op fun n => (d n).elim 1 (R n).test

lemma steps (d e) : Commute (X.step d) (X.step e) :=
  X.commute _ _ (.of_forall fun n => by
    cases d n with
    | none => exact Commute.one_left _
    | some d =>
      cases e n with
      | none => exact Commute.one_right _
      | some e => exact (R n).circuit.sys.test_commute ..)

variable {α : Type} (stepAt : ∀ n, α → Option (T n).D)

lemma img (d x) :
    (X.step d).img (X.cls x) = X.cls fun n =>
      ((d n).elim 1 (R n).test).img (x n) :=
  X.toRoll.img _ _

lemma ker (d) :
    (X.step d).pre ⊥ = X.cls fun n => ((d n).elim 1 (R n).test).pre ⊥ := by
  rw [X.bot_cls]
  exact X.pre _ _

private lemma list_img (l : List α) (x) :
    (l.map (fun a => X.step (stepAt · a))).prod.img (X.cls x) =
      X.cls fun n => ((l.filterMap (stepAt n)).map (R n).test).prod.img (x n) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,RMap.mul_img,ih,X.img]
    congr 1
    ext1 n
    cases hd : stepAt n a <;> simp [hd]

private lemma base (m : Menu I) (t) :
    m.base X.axis t = X.cls fun n => m.base (R n).ax t := by
  let a (i : I) (t : ℝ) := fun n => (R n).ax i t
  rw [← map_base_lattice X.cls.toLatticeHom (map_bot X.cls) (a := a)
    (b := X.axis) (fun _ _ => rfl)]
  refine congrArg X.cls (funext fun n => ?_)
  let f : LatticeHom (∀ n, (R n).Out) (R n).Out := ⟨⟨fun x => x n, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact map_base_lattice f rfl (a := a) (b := (R n).ax) (fun _ _ => rfl) ..

private lemma clip (m : Menu I) (M) (l : List α) (t) :
    m.clip X.axis M (l.map (fun a => X.step (stepAt · a))).prod.img t =
      X.cls fun n => m.clip (R n).ax M ((l.filterMap (stepAt n)).map (R n).test).prod.img t := by
  rw [Menu.clip,X.base,X.base,list_img,X.sup_cls]; rfl

lemma glue (hg : ∀ n, (R n).Glue w (T n).v)
    (m : Menu I) (hw : m.w = w.size) (hz : m.z m.i = 1)
    {M} (hM : 0 ≤ M) {s t : Set I} (h : s ∩ t ⊆ {m.i}) {l r : List α}
    (hl : ∀ n, (T n).deck.On s (l.filterMap (stepAt n)))
    (hr : ∀ n, (T n).deck.On t (r.filterMap (stepAt n))) :
    m.Glue X.axis M
      (l.map (fun a => X.step (stepAt · a))).prod.img
      (r.map (fun a => X.step (stepAt · a))).prod.img := by
  unfold Menu.Glue
  simp_rw [X.clip,X.base]
  have dlim : Tendsto (fun n => (w.vol / (T n).rate) * (gap (⊤ : (R n).Out) ⊥ / m.H))
      U.f (𝓝 (gap (⊤ : X.L) ⊥ / m.H)) := by
    rw [X.top_cls, X.bot_cls]
    simp_rw [← mul_div_assoc]
    exact (X.gaps ..).div_const _
  refine Glued.limit ?_ dlim (fun _ _ => X.gaps ..) (fun _ _ => X.gaps ..) (fun _ _ => X.gaps ..)
  exact .of_forall fun n => Glued.scale _
    ((R n).menu_glue (hg n) m hw hz hM h (hl n) (hr n))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end Film

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
