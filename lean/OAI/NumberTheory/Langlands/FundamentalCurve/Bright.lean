module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Runs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ripe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.WireProof
import OAI.NumberTheory.Langlands.FundamentalCurve.CrossMap
import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Compatible.CrossHilbert
import OAI.NumberTheory.Langlands.FundamentalCurve.Pool
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic

/-!
# Bright briefs

How to get dense efficient briefs on a level:

* use density and efficiency for stable operator vectors;
* attain any operator reading via a frame on one wire, using matrix
  saturation, elliptic frame existence and merging countable sets;
* so attain via a brief; adjust rank with spectators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow Forms ED _root_.CategoryTheory

/-- Every point on an appropriate ring admits unary framing. -/
def CanFrame (k : Type) [Field k] [Division] [Algebra K0 k] [Points k] [Points.FramesAPI k] : Prop :=
  ∀ (S : CommAlgCat.{0} k), Trop.ManyUnits k S → MatSat.Closed S →
    ∀ p : Phi S, ∃ x : Framed k Unit S, x.phi 1 = p

namespace Scores

variable {k W : Type} [Field k] {G : Ground} {A : Arena G}
  {P : Pool W} {d : Model k P} {s : Scores A d.R}

/-- Gather any countable set onto one word, fixing one other word. -/
def Gathers (s : Scores A d.R) : Prop :=
  ∀ {X : Set d.R}, X.Countable → ∀ I, ∃ (f : d.R →ₐ[k] d.R) (J : Finset P.I),
    (∀ x, s.rat x → s.rat (f x)) ∧ (∀ x ∈ d.onWord I, f x = x) ∧
    ∀ x ∈ X, f x ∈ d.onWord J

variable [Division] [Algebra K0 k] [Points k] [Points.FramesAPI k]
  [Points.HeightAPI k] [s.Play d] [(s.meter k).Regular]
  [(s.meter k).Carries (s.meter k).height] [(s.meter k).HasSt d]

local notation "m" => s.meter k

lemma Charged.framed (h : s.Charged) (hg : s.Gathers) (hF : CanFrame k)
    {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] d.R} (hr : (m).Rational ρ)
    {I} (hi : ∀ x, ρ x ∈ d.onWord I) (p : Phi R) :
    ∃ (U : CommAlgCat.{0} k) (σ : U →ₐ[k] d.R) (x : Framed k Unit U) (J : Finset P.I),
      (m).Rational σ ∧ (∀ a, σ a ∈ d.onWord J) ∧
      (m).v d σ (x.phi 1) = (m).v d ρ p ∧ (m).q σ (x.phi 1) = (m).q ρ p := by
  obtain ⟨S,g,u,eq,gr,gu,gc⟩ := h.ripe ρ hr hi
  have many : Trop.ManyUnits k S := by
    intro n v hv
    by_contra! hn
    have : Uncountable k := Meter.Regular.uncountable («m» := m)
    exact Set.not_countable_univ (α := k) (((Meter.Regular.primitive («m» := m) g gr n v hv).union
      hn.countable).mono (fun c _ => or_iff_not_imp_left.mpr (fun h => gu _ (not_not.mp h))))
  let i : R ⟶ S := CommAlgCat.ofHom u
  obtain ⟨x,hx⟩ := hF S many gc (Phi.map i p)
  obtain ⟨t,ht,down⟩ := x.countable_supp
  obtain ⟨f,J,fr,fix,mem⟩ := hg (ht.image g) I
  let τ := f.comp g
  have eq' : τ.comp i.hom = ρ := by
    ext a
    change f ((g.comp u) a) = ρ a
    rw [eq, fix _ (hi a)]
  have rt : (m).Rational τ := fun a => fr _ (gr a)
  let B := (d.onWord J).comap τ
  let U := CommAlgCat.of k B
  let j : U ⟶ S := CommAlgCat.ofHom B.val
  obtain ⟨y,hy⟩ := down j.hom Subtype.val_injective
    (fun a ha => ⟨⟨a,mem _ ⟨a,ha,rfl⟩⟩,rfl⟩)
  have he : Phi.map j (y.phi 1) = Phi.map i p := by
    rw [← hx, ← hy]
    exact (y.phi_map _ _).symm
  refine ⟨U, τ.comp j.hom, y, J, fun a => rt _, fun a => a.2, ?_, ?_⟩
  · rw [rt.v_comp, he, ← rt.v_comp, eq']
  · rw [rt.q_comp, he, ← rt.q_comp, eq']

end Scores


namespace Tower.Level

open ArithmeticIntersections Arith Wires Frame

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] [Division] [Algebra K0 B.k]
  [Points B.k] [Points.HeightAPI B.k] [Points.FramesAPI B.k]
  {L : T.Level} [L.CoreScores] [L.Stable] [L.Routes]

lemma resize {x : Brief L.scalarHom} (hx : x.Good) {r : ℝ} (hr : 0 < r) :
    ∃ y : Brief L.scalarHom, y.Good ∧ y.rank = r ∧ image y = image x ∧ y.cost = x.cost := by
  have hp := div_pos hr hx.pos
  obtain ⟨X,e⟩ := Routes.rank (L := L) _ hp
  let Z := L.wire X
  have er : Z.rank = r/x.rank := (L.wire_rank_size _).trans e
  have hz : 0 < Z.rank := er ▸ hp
  refine ⟨⟨_,x.frame,x.act.left Z⟩, hx.left hz, ?_, L.route_echo.spect hx hz _, hx.q_left hz _⟩
  exact (L.H.rank_tensor ..).trans
    ((congrArg (x.rank * ·) er).trans (mul_div_cancel₀ _ hx.pos.ne'))

variable [L.opMeter.Regular] [L.opMeter.Carries L.opMeter.height]

omit [Division] [Algebra K0 B.k] [Points.FramesAPI B.k] in
lemma route_word {R : CommAlgCat.{0} B.k} {ρ : R →ₐ[B.k] B.model.R}
    (hr : L.opMeter.Rational ρ) {I} (hi : ∀ a, ρ a ∈ B.model.onWord I) :
    ∃ x : Signal L.scalarHom R, x.Good ∧ L.route x = L.opMeter.v B.model ρ ∧
      x.q = L.opMeter.q ρ := by
  let P : Pool L.wires.Live := B.pool
  let : L.score.Play (B.model : Model B.k P) := CoreScores.play (L := L)
  obtain ⟨w,rfl⟩ := P.exists_word I
  have h := L.frame_good.toSound
  obtain ⟨σ,rfl⟩ := h.lift_word w ρ hi
  have e := L.frame_good.place_embeds w
  have hs : (L.wires.meter w.obj).Rational σ := fun a => e.rat.mp (hr a)
  obtain ⟨τ,rfl⟩ := L.plug_lift σ hs
  let p : L.Port R := ⟨w.obj, τ⟩
  have hp := p.good_of_out (word_pos w) hs
  refine ⟨p.signal, hp, ?_, ?_⟩
  · rw [← p.eq_route hp]
    ext a
    exact (L.wireStable.place h w hs a).symm
  · rw [← p.out_q hp]
    have f : (L.wires.meter w.obj).Through L.opMeter 1 (h.place w) :=
      ⟨zero_le_one, map_one _, fun _ _ => map_mul _ _ _, fun hx => e.rat.mpr hx, 0, fun x hx => by
        rw [e.height hx, one_mul, sub_self, abs_zero]⟩
    obtain ⟨_,_⟩ := Routes.wire (L := L) _ (word_pos w)
    exact RatPSD.ext (fun a => ((f.q hs (fun _ => rfl) a).trans (one_mul _)).symm)

variable [Points.AccessAPI B.k]

lemma bright (h : L.score.Charged) (hg : L.score.Gathers) (hF : CanFrame B.k)
    {R : CommAlgCat.{0} B.k} {ρ : R →ₐ[B.k] B.model.R} (hr : L.opMeter.Rational ρ)
    (p : Phi R) :
    ∃ y : Brief L.scalarHom, y.Good ∧ image y = L.opMeter.v B.model ρ p ∧
      y.cost = L.opMeter.q ρ p := by
  have hs := L.frame_good.toSound
  obtain ⟨w,S,i,σ,q,eq,rfl⟩ := hs.phi_word ρ p
  have hi : ∀ a, (ρ.comp i.hom) a ∈ B.model.onWord w.rows := by
    rw [← eq]
    exact fun _ => hs.place_mem _ _
  obtain ⟨U,τ,x,J,t,mem,ev,ec⟩ := h.framed hg hF (fun a => hr (i a)) hi q
  obtain ⟨z,hz,zv,zc⟩ := route_word t mem
  refine ⟨⟨_, x, z⟩, hz, ?_, ?_⟩
  · rw [← hr.v_comp, ← ev, ← zv]
    rfl
  · rw [← hr.q_comp, ← ec, ← zc]
    rfl

theorem denseBrief (h : L.score.Charged) (hg : L.score.Gathers) (hF : CanFrame B.k) :
    L.DenseBrief := by
  intro v ε he
  obtain ⟨_, ⟨R,ρ,hr,p,rfl⟩, hp⟩ := Metric.mem_closure_iff.mp (L.opMeter.dense_v B.model v) ε he
  obtain ⟨S,σ,q,hs,e,c⟩ :=
    L.score.meter_compatible.exists_near hr p (lt_add_of_pos_right _ he)
  obtain ⟨x,hx,u,a⟩ := bright h hg hF hs q
  obtain ⟨y,hy,r,yv,yc⟩ := resize hx zero_lt_one
  refine ⟨y, hy, r, ?_⟩
  erw [yv, yc, u, a, e, dist_comm]
  exact ⟨hp, sub_lt_iff_lt_add'.mpr c⟩

end Tower.Level

end OAI.NumberTheory.Langlands.FundamentalCurve
