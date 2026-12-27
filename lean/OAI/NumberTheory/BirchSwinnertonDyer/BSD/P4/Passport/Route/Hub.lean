module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route.Guards
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk.VertexAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk.Tickets

/-!
# Hub: layout and seals across trial scales
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route

open Common TruncPath
open scoped Analytic

open Columns Stamp Interp P2

variable {D : Desk} {p : D.Way} {t : Trial}

def scale (r : ℝ) (t : Trial) := r * (1 + t.h / t.w)

/-- All data for crossing the border. The itinerary at any trial
can be laid out finely enough to obtain locality at its kiosks. -/
structure Hub (D : Desk) (p : D.Way) where
  B : Book D
  P : Plan D
  K (i) : Kiosk B.system (P.sheet i) (P.zone i)
  c : ℝ
  B₀ : Pole
  one_le : 1 ≤ c
  nonneg : 0 ≤ B₀
  charged (i) : Charged (K i).s c B₀
  guard (i) : Guarded (K i) P.K c
  bound (i) : (K i).r ≤ c
  cost : ℝ
  cost_nonneg : 0 ≤ cost
  layout (t : Trial) : Layout P p cost (scale c t)


lemma hub (D : Desk) (p : D.Way) : Nonempty (Hub D p) := by
  obtain ⟨B⟩ := Atlas.nonempty D.XΩ D.d D.aΩ
  let good (F : Sheet D.XΩ) := ∀ S, Safe S → Nonempty (Kiosk B.system F S)
  have cover (x) : ∃ F, good F ∧ ∃ v, F.φ.onPts Ω v = x := by
    obtain ⟨_,h⟩ := B.solvable
    let : B.site.U.Aff :=
      ⟨AlgebraicGeometry.isAffine_of_isAffineHom D.XΩ.scheme.hom⟩
    obtain ⟨F,hF,hg⟩ := exists_kiosk _ h x
    exact ⟨F,hg,hF⟩

  obtain ⟨P,hP,k,hk,layout⟩ := D.layouts p good cover
  let K (i) := (hP i _ (P.safe i)).some
  obtain ⟨a,ha,B₀,hB,charge⟩ := exists_charged_finite (fun i => (K i).s)
  choose b _ g using (fun i => guarded (K i) _ P.compact)
  let f (i) := max (b i) (K i).r
  obtain ⟨d,hd⟩ := (Set.finite_range f).bddAbove
  let c := max a d
  have hc : 1 ≤ c := ha.trans (le_max_left ..)
  have hf (i) : f i ≤ c := (hd (Set.mem_range_self i)).trans (le_max_right ..)
  refine ⟨⟨B,P,K,c,B₀,hc,hB,
    fun i => (charge i).mono (le_max_left ..) le_rfl,
    fun i => (g i).mono ((le_max_left ..).trans (hf i)),
    ?_,k,by linarith,?_⟩⟩
  · exact fun i => (le_max_right ..).trans (hf i)
  · intro t
    exact (layout _ (mul_nonneg (by linarith)
      (add_nonneg zero_le_one (div_nonneg t.nonneg t.real_pos.le)))).some

namespace Hub

variable (u : Hub D p)

def price := u.cost * (1 + u.c)

lemma price_bound (t : Trial) :
    Real.exp (u.cost * (1 + scale u.c t)) ≤ Real.exp (u.price * (1+t.h/t.w)) := by
  rw [price, mul_assoc]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ u.cost_nonneg
  rw [add_mul, one_mul]
  exact add_le_add (le_add_of_nonneg_right (div_nonneg t.nonneg t.real_pos.le)) le_rfl

local notation "Y" => u.layout t

def booth (e : (Y).L.Edge) := u.K ((Y).i e)

def port (e : (Y).L.Edge) : Bool → u.P.zone ((Y).i e)
  | false => (Y).a e
  | true => (Y).b e

def stop (e : (Y).L.Edge) : Bool → (Y).L.Vertex
  | false => (Y).L.src e
  | true => (Y).L.tgt e

lemma port_over (e : (Y).L.Edge) (w) :
    (u.P.sheet ((Y).i e)).φ.onPts Ω (u.port e w) = (Y).x (u.stop e w) := by
  cases w
  · exact (Y).src e
  · exact (Y).tgt e

abbrev place (γ : ArchSector) (e : (Y).L.Edge) (w : Bool) :=
  (Y).pose γ (u.stop e w)

lemma place_over (γ : ArchSector) (e : (Y).L.Edge) (w : Bool) :
    (u.place γ e w).proj = D.spot γ ((Y).x (u.stop e w)) :=
  (Y).proj ..


abbrev border (e : (Y).L.Edge) := span (u.booth e) (u.port e)

abbrev directions (e : (Y).L.Edge) : Manual (u.border e) D.height t :=
  manual (u.booth e) (u.port e) t (u.place 1 e)

abbrev H (m : ℕ+) (γ : ArchSector) (v : (Y).L.Vertex) :=
  D.H m ((Y).proj 1 v) ((Y).proj γ v)

lemma issue (γ : ArchSector) (e : (Y).L.Edge) :
    ∃ s : Seal (u.border e) D.height t,
      s.Clear u.c γ ∧
      (e ∈ Set.range ((Y).trail γ).edge → s.Local γ) ∧
      ∀ m h, s.Inks (u.directions e) m h (u.H m γ ((Y).L.src e)) (u.H m γ ((Y).L.tgt e)) := by
  have g : Guarded (u.booth e) u.P.K u.c := u.guard _
  obtain ⟨s,hs,l⟩ := g (u.port e) t γ (u.place γ e)
    (fun _ => (Y).mem ..)
    (fun w => by rw [port_over]; exact u.place_over ..)
  refine ⟨s,hs,?_,l.inks (u.port_over e) (u.place_over γ e) (u.place_over 1 e)⟩
  intro he
  apply l.locality (u.port_over e) (u.place_over γ e) D.pose_cover.isCoveringMap
  obtain ⟨f,⟨cf,sf,tf,d⟩,p,hp⟩ := (Y).step γ e he
  refine ⟨f,⟨cf,sf,tf,fun i j => (d i j).trans ?_⟩,p,hp⟩
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (u.bound _)
    (add_nonneg zero_le_one (div_nonneg t.nonneg t.real_pos.le))))


lemma H_start (γ : ArchSector) (m : ℕ+) :
    u.H m γ (Y).L.start = D.H m (D.root_spot 1) (D.root_spot γ) :=
  D.H_congr m _ _ _ _ (Y).start ((Y).root 1) ((Y).root γ)

lemma H_finish (γ : ArchSector) (m : ℕ+) :
    u.H m γ (Y).L.finish = D.H m (D.tip_spot p 1) (D.tip_spot p γ) :=
  D.H_congr m _ _ _ _ (Y).finish ((Y).tip 1) ((Y).tip γ)

end Hub

lemma tickets (D : Desk) (p : D.Way) : D.Tickets p := by
  obtain ⟨u⟩ := hub D p
  refine ⟨_,u.one_le,_,u.nonneg,u.price,fun t => ?_⟩
  let Y := u.layout t
  let P : D.Packet t := ⟨Y.L,Y.n,u.border,u.directions⟩
  refine ⟨P,⟨Y.length.trans (u.price_bound t), Y.card.trans (u.price_bound t),
    fun e => u.charged _, fun γ => ?_⟩⟩
  choose z hc hl hi using (fun e : Y.L.Edge => u.issue γ e)
  refine ⟨⟨z,Y.trail γ⟩,hc,fun s => hl _ ⟨s,rfl⟩,fun m h => ?_⟩
  refine ⟨u.H m γ,?_,u.H_finish γ m,fun e => hi e m h⟩
  intro i
  rw [u.H_start γ m]
  apply D.H_root

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route
