module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.BuildAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.FieldMeso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.AssaySupply
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SymAPI
public import OAI.NumberTheory.Langlands.OC.Input
public import OAI.NumberTheory.Langlands.Tensor.EuclideanHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RawPG.RawPG
import OAI.NumberTheory.Langlands.Rat
import OAI.NumberTheory.Langlands.Tensor.ComparisonCompact

/-!
# Assembling uniform mesoscopic realizations over single fields
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Spin

open OC Separation Filter MeasureTheory
open _root_.NumberField Tensor
set_option autoImplicit false

def push (s : Scale) : Ultrafilter ℕ+ := s.U.map fun i => ⟨s.K i,s.K_pos i⟩

theorem push_top (s : Scale) : (push s).toFilter ≤ atTop := by
  change Tendsto (fun i => (⟨s.K i,s.K_pos i⟩ : ℕ+)) s.U atTop
  apply tendsto_atTop.2
  intro n
  exact (s.grows.eventually (eventually_ge_atTop n.val)).mono
    (fun _ h => show n.val ≤ _ from h.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))


/-- Assembly hypothesis. -/
def Produces : Prop :=
  ∀ [DecorKit] {F : LField} (s : Scale), Function.Injective s.K →
  ∀ {B : Type} {a : Assay F B} [IsLeftCancelMul (Rows.Grade a.C)]
    {S : LMS a.fabric.C} {X : Floor a S} {v}, Factory (push s) v X →
  ∃ (R : Arith) (_ : LengthComplete R.N),
    R.Full ∧ R.Trimmed ∧ Nonempty (Input s F R) ∧
    ∀ {L m : ℕ} {γ H c ε : ℝ} {g : Finset (Gate L m)},
      0 < γ → 0 < H → 0 < c → 0 < ε →
      Achievement S γ H c ε g →
      ∃ E : R.N, ∃ G : WordScore L m E, 0 < len R.N E ∧ MesoFlag γ H c ε g G

variable {F : LField}

/-- Universal request, accepted if having a seed supply in all contexts. -/
structure Request where
  L : ℕ
  m : ℕ
  ε : ℝ
  pos : 0 < ε
  g : Finset (Gate L m)

def Request.size (r : Request) : ℕ+ := ⟨Fintype.card (Words r.L r.m),Fintype.card_pos⟩

variable (γ H c : ℝ)

def Good (r : Request) : Prop :=
  ∀ {F : LField} (G : Sheet F) (P : Price ℂ F),
    P.MetricLaw .trivial → (∀ K, G.raw K = Raw.ofPrice P) →
    ∀ {B : Type} (a : Assay F B) (p : B → ℕ+) (b : B), p b = r.size →
      SeedSupply G a.fabric p b γ H c r.ε r.g

def accepts : ClassPred :=
  fun C _ _ _ _ =>
    ∀ r : Request, Good γ H c r →
      ∃ E : C, ∃ G : WordScore r.L r.m E,
        0 < len C E ∧ MesoFlag γ H c r.ε r.g G

theorem uniform [SeedAPI] :
    ∃ γ > 0, ∃ H > 0, ∃ c > 0, UniformMeso (accepts γ H c) := by
  obtain ⟨γ,hγ,H,hH,c,hc,u⟩ := SeedAPI.supply
  refine ⟨γ,hγ,H,hH,c,hc,γ,hγ,H,c,fun m hm t ε hp => ?_⟩
  filter_upwards [u m hm t ε hp] with L hL C _ _ _ _ h g hg
  apply h ⟨L,m,ε,hp,g⟩
  intro F G P law raw B a p b size
  exact hL g hg G P law raw a a.fabric p b () (congrArg Subtype.val size)

private theorem nonarch (τ : Tariff F) (h : τ.side = 0) : IsNonarchimedean τ.abs := by
  cases τ with
  | finite _ n => exact n
  | infinite σ k hk =>
    change k/2 = 0 at h
    linarith

open Classical in
private theorem trivial_abs (x : F) (ne : x ≠ 0) :
    AbsoluteValue.trivial x = (1:ℝ) := AbsoluteValue.trivial_apply ne

variable [RawPG] [VolAPI] [IsTotallyComplex F]

private theorem sheet (ef : EuclideanBasic)
    (U : Ultrafilter ℕ+) (v : FinPlace F) :
    ∃ (G : Sheet F) (P : Price ℂ F),
      Charged U v G ∧ P.MetricLaw .trivial ∧ (∀ K, G.raw K = Raw.ofPrice P) := by
  obtain ⟨P, law, _, laws⟩ := ef ℂ F
  classical
  let G : Sheet F := {
    U := U
    abs _ := AbsoluteValue.trivial
    nonarch _ := nonarch (F := F) .trivial rfl
    scale _ := 1
    pos _ := zero_lt_one
    tiny d := by
      rw [trivial_abs _ (inv_ne_zero (by exact_mod_cast d.pos.ne')),Real.log_one,mul_zero]
      exact tendsto_const_nhds
    raw _ := Raw.ofPrice P
    law _ := (VolAPI.price law rfl).law
  }
  refine ⟨G,P,⟨rfl,fun _ => trivial_abs,fun _ => RawPG.price law, ?_⟩,law,fun _ => rfl⟩
  intro K c hc
  obtain ⟨μ,m,b⟩ := laws (fun _ : Unit => v.toPlace)
    (fun _ _ _ => Subsingleton.elim ..) (fun _ => trivial) (fun _ => c) (fun _ => hc)
  refine ⟨P, μ (), rfl, ⟨law,m (),b⟩,(m ()).ae.mono fun _ h => h.toMetricLaw⟩

variable [CostAPI] [SymAPI] [ScheduleAPI] [RouteAPI] [DecorKit] [FlagAPI] [FromInput]

theorem field (hγ : 0 < γ) (hH : 0 < H) (hc : 0 < c)
    (ef : EuclideanBasic) (supply : AssaySupply) (produce : Produces)
    (s : Scale) (inj : Function.Injective s.K) :
    ∃ (R : Arith) (_ : LengthComplete R.N), R.Full ∧ R.Trimmed ∧
      accepts γ H c R.N ∧ ∃ d : Data s R, d.Good F := by
  obtain ⟨v⟩ := inhabitedFinPlace F
  obtain ⟨G,P,charge,law,raw⟩ := sheet ef (push s) v
  -- One coupon for each good request.
  let B := {r : Request // Good γ H c r}
  obtain ⟨a, cancel⟩ := supply F B
  let p (b : B) := b.val.size
  choose A x same small coupon using fun b : B => b.property G P law raw a p b rfl
  -- Touch all simultaneously by initial sticky symmetrization.
  obtain ⟨sym, sticky, touch⟩ := SymAPI.initial G x same small
  obtain ⟨S,X,⟨f⟩,r,e,reach⟩ := build (push s) v (push_top s) ⟨G,sym⟩ charge sticky
  -- Coupon property yields all achievements; now form arithmetic.
  obtain ⟨R, complete, full, tr, ⟨input⟩, score⟩ := produce s inj f
  obtain ⟨d,good,-⟩ := FromInput.realize input
  refine ⟨R,complete,full,tr,?_,d,good⟩
  intro q hq
  exact score hγ hH hc q.pos (coupon ⟨q,hq⟩ sym (sticky.dominance _) (touch _) r S e reach)

theorem fieldMeso [SeedAPI]
    (ef : EuclideanBasic) (supply : AssaySupply) (produce : Produces) :
    FieldMeso := by
  constructor
  obtain ⟨γ,hγ,H,hH,c,hc,u⟩ := uniform
  exact ⟨_,u,fun _ _ => field _ _ _ hγ hH hc ef supply produce⟩

end Spin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
