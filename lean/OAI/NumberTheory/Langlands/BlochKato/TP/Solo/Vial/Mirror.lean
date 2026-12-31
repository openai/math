module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Calx
public import OAI.NumberTheory.Langlands.BlochKato.TP.Archway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Vial.Prism
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Drop
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Shift

/-!
# The dust dock retains two-scale information

We verify `Vial` (see its documentation for the module formulation)
at every pier for suitable dust docks. Beyond the ordinary dock properties,
the key input is strong exclusion for level multiples at radii distinctly
below the level: their entire orbit under hyperintegers is negligible
(`gap` in theorem `mirror`).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Vial
open Scale Studio DC Function Filter CX

/-- Repeat a sequence across all columns. -/
@[expose] public def across (I : ℕ → Type) : raindrop →+* Aqp I where
  toFun x := ⟨fun n _ => x.val n,
    mem_Aqp.mpr (fun a => by rw [a.eval_uniform]; exact x.property)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

section

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F : Fabric R T} {a : Dust F} {I : ℕ → Type} {φ : Zrows I →+* F.A.End}

/-- Evaluate on slot cohomology. -/
@[expose] public def day (F : Fabric R T) (c t i) :
    F.Op F ∅ 0 →+* Module.End R ((F.slot c t).H i) :=
  (End.hRing _ i).comp <| (Fabric.Op.diagRing t).comp <|
    Fabric.Op.restrictRing (F.covers_subset (Set.empty_subset c))

variable {c : Set T} (r : a.Row φ) (g : a.Good c)

include g

/-- Even at the top-cut resolution (less precise than that used to
define rounding), tiny scalars act by zero. -/
private theorem tiny_coef (t i) (x : raindrop) (hx : QP (topCut * uf.cls x.val)) :
    day a.X c t i (r.coef (across I x)) = 0 := by
  have e : (((r.coef (across I x)).cut (Set.empty_subset c)).diag t) = 0 := by
    rw [r.coef_cut g]
    apply Hom.ext
    rw [Dust.Select.act_diag]
    let y := across I x
    let k := Round.floor_round y
    let h := (r.select g).row t
    change h.ofRound (g.win t) k = 0
    apply LinearMap.ext
    intro z
    obtain ⟨z, rfl⟩ := (g.win t).surj z
    refine ((h.rep (g.win t) k z).zero_iff den_Q).mpr (h.small topCut_ge den_Q.one_le ?_ z.2)
    intro s
    have he := k.error s
    rw [show s.eval y.val = uf.cls x.val from s.eval_uniform x.val] at he
    rw [mul_comm _ topCut, mul_div_assoc]
    have hm : QP (topCut * ((s.eval (Round.floor y)).intReal / Q.intReal - uf.cls x.val)) := by
      rw [topCut, mul_right_comm]
      exact he.mul (by growth [huge_N])
    rw [mul_sub] at hm
    simpa only [sub_add_cancel] using hm.add hx
  exact (congrArg (fun z => Hom.H z i) e).trans (Hom.zero_H _)

private def hour (t) : HZ →+* DC.End (F.slot c t) where
  toFun := (g.toOK.ball_drift c t).z
  map_zero' := Hom.ext (map_zero (g.toOK.ball c t).hz)
  map_one' := Hom.ext (map_one (g.toOK.ball c t).hz)
  map_add' _ _ := Hom.ext (map_add (g.toOK.ball c t).hz ..)
  map_mul' _ _ := Hom.ext (map_mul (g.toOK.ball c t).hz ..)

private theorem hour_rf (t r z) :
    (hour g t r).f ((F.rf c t).f z) =
      (F.rf c t).f ⟨(a.act r).f z.val, g.goes r t z.2⟩ := rfl

private theorem hour_kill (t) (kill : a.act M = 0) : hour g t M = 0 := by
  apply Hom.ext_apply
  intro z
  obtain ⟨x, rfl⟩ := F.rf_surj _ _ z
  rw [hour_rf]
  have e : (a.act M).f x.val = 0 := by rw [kill]; rfl
  rw [show (⟨_, _⟩ : (F.w t).cx) = 0 from Subtype.ext e, map_zero]
  rfl

variable {t : T} {i : ℤ}

private def fits (z : (F.slot c t).H i) (x : (a.X.slot c t).H i) : Prop :=
  ∃ w, (a.prior_goes.map c t).H i w = z ∧
    (g.toOK.pass_goes.map c t).H i ((a.gate_goes.map c t).H i w) = x

private theorem slide_rep (d : HZ) (hd : Den d) (m : HZ) (s : raindrop)
    (hm : m.intReal = d.intReal * uf.cls s.val) (w : a.post.slot c t) :
    (g.win t).Rep d ((hour g t m).f ((a.prior_goes.map c t).f w))
      (((r.coef (across I s)).every c t).f
        ((g.toOK.pass_goes.map c t).f ((a.gate_goes.map c t).f w))) := by
  have rd : Round d (fun n _ => m.rep n) (across I s) := by
    refine ⟨hd, fun b => ?_⟩
    rw [b.eval_repeat, show b.eval (across I s).val = uf.cls s.val from b.eval_uniform s.val,
      hm, mul_div_cancel_left₀ _ (one_pos.trans_le hd.one_le).ne', sub_self, mul_zero]
    exact qp_zero
  let h := (r.select g).row t
  have e : h.act (g.win t) (across I s) = h.ofRound (g.win t) rd :=
    h.unique (g.win t) (Round.floor_round _) rd rfl
  rw [Fabric.Op.every, r.coef_cut g, Dust.Select.act_diag, ← g.π_post, e]
  have k := h.rep (g.win t) rd ⟨_, (g.toOK.ball_top _).mpr ⟨w, rfl⟩⟩
  rw [h.uniform] at k
  exact k

private theorem slide (d : HZ) (hd : Den d) (m : HZ) (s : raindrop)
    (hm : m.intReal = d.intReal * uf.cls s.val) z x (u : fits g z x) :
    ((g.toOK.fade d.intReal c).diag t).H i ((hour g t m).H i z) =
      ((g.toOK.shift_goes hd).map c t).H i
        (day a.X c t i (r.coef (across I s)) x) := by
  obtain ⟨w, rfl, rfl⟩ := u
  let left := (hour g t m).comp (a.prior_goes.map c t)
  let right := ((r.coef (across I s)).every c t).comp
    ((g.toOK.pass_goes.map c t).comp (a.gate_goes.map c t))
  have eq (v) : ((g.toOK.fade d.intReal c).diag t).f (left.f v) =
      ((g.toOK.shift_goes hd).map c t).f (right.f v) :=
    (g.shift_win hd ..).mp (slide_rep r g d hd m s hm v)
  have sq := square_H eq i w
  unfold left right at sq
  rw [Hom.comp_H, Hom.comp_H, Hom.comp_H] at sq
  exact sq

end

variable {E : Point}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {F : Fabric E.R (HD I K)}
variable {a : Dust F} {s : F.Spin} {c : Set (HD I K)} {t : HD I K} {i : ℤ}
variable {p : ℕ} [Fact p.Prime] {V : Fabric E.R (HD I K)} {f : F.A ⟶d V.A}
variable (sh : a.Shadow p V f) (h : a.Stir s)
variable {P : Hull E I K} {j : V.A ⟶d P.F.A} (mig : V.Goes P.F j)
variable {Use : Fabric E.R (HD I K) → Prop} {φ : Zrows I →+* F.A.End}


private def span : F.slot c t ⟶d P.F.slot c t :=
  (mig.map c t).comp (sh.reduction.map c t)

omit [Fact p.Prime] in
private theorem lift_fit
    (g : a.Good c)
    (epi : Surjective ((a.gate_goes.map c t).H i))
    (z x) (pair : (sh.dock h mig).Pair (d := t) z x) :
    ∃ w, fits g w x ∧ (span sh mig).H i w = z := by
  obtain ⟨b, rfl, rfl⟩ := pair
  obtain ⟨v, rfl⟩ := epi b
  refine ⟨_, ⟨v, rfl, ?_⟩, ?_⟩
  · rw [Dock.xH, Dust.Shadow.x_every]
  · rw [span, Dock.pH, Dust.Shadow.p_every, Hom.comp_H, Hom.comp_H,
      LinearMap.comp_apply, LinearMap.comp_apply, square_H sh.seal_slot_gate]

omit [Fact p.Prime] in
private theorem cast_slide (g : a.Good c) (u : HZ)
    (v : P.F.A.End) (go : P.F.Carries P.F v 0)
    (eq : ∀ z, j.f (f.f ((a.act u).f z)) = v.f (j.f (f.f z)))
    (z) :
    (span sh mig).H i ((hour g t u).H i z) =
      day P.F c t i (go.op ∅) ((span sh mig).H i z) := by
  change _ = (((go.op ∅).restrict _).diag t).H i ((span sh mig).H i z)
  rw [Fabric.Carries.restrict_op]
  refine square_H (fun x => ?_) i z
  obtain ⟨x, rfl⟩ := F.rf_surj _ _ x
  rw [hour_rf, span, Hom.comp_f, LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [Fabric.Goes.map_rf, Fabric.Op.diag, Fabric.Carries.op_map, Fabric.Carries.map_rf]
  exact congrArg _ (Subtype.ext (eq x.val))

public theorem mirror (b : a.Boarded Use) (k : Pier Use c t i)
    (inj : Injective ((mig.map c t).H i))
    (r : a.Row φ)
    (y : (ℕ → ℤ_[p]) →+* P.F.Op P.F ∅ 0)
    (trunc : ∀ z, (∀ᶠ n in uf.f, (p : ℤ_[p]) ^ height p n ∣ z n) → y z = 0)
    (inter : ∀ T : ℕ → ℤ, ∃ v : P.F.A.End, ∃ go : P.F.Carries P.F v 0,
      y (fun n => ↑(T n)) = go.op ∅ ∧
      ∀ z, j.f (f.f ((a.act (uf.cls T)).f z)) = v.f (j.f (f.f z)))
    (kill : a.act M = 0)
    (gap : ∀ d : HR, d ≥ 1 → (∀ w, QP w → w * d < Q.intReal) →
      ∀ (q : HZ) (u : HR), u ≥ 1 → a.b d ⊓ a.zone p ≤ (a.b u).comap (a.act q)) :
    Vial ((sh.dock h mig).Pair)
      ((day a.X c t i).comp (r.coef.comp (across I)))
      ((day P.F c t i).comp y) := by
  have g := b.good (fun G u => (k.conc G u).1)
  have van G (u : Use G) : (G.slot c t).Van (i-1) :=
    (k.conc G u).2 _ (by omega)
  refine prism (fits g) ((span sh mig).H i)
    ((End.hRing _ i).comp (hour g t)) (fun d => ((g.toOK.fade d c).diag t).H i)
    (tiny_coef r g t i) ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rw [RingHom.comp_apply, trunc z hz, map_zero]
  · exact lift_fit sh h mig g
      (g.gate_epi t i (b.piece_van (fun G u => (k.conc G u).2 _ (by omega)) b.toOK.elig_axle))
  · intro T z
    obtain ⟨v, go, e, sq⟩ := inter T
    rw [RingHom.comp_apply (day P.F c t i) y, e]
    exact cast_slide sh mig g _ v go sq z
  · rw [RingHom.comp_apply, hour_kill g t kill, map_zero]
  · intro d hd
    exact ⟨_, g.shift_mono hd t i (van _ (b.fog_use _)), slide r g d hd⟩
  · intro d hd sep z fd pz q u hu
    refine sh.drop g (fun _ hv => van _ (b.bites hv b.root (b.le hv)))
      d u q (gap d hd sep q u hu) z fd ?_
    apply inj
    rw [map_zero]
    rw [span, Hom.comp_H] at pz
    exact pz

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Vial
