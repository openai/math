module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cargo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Slalom
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Scan
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Tour.Invoice

/-! # Flight at a decisive padded crop -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol

open Alps Alps.Rise Teller Wall Lab Venue

variable {M : Model t hp s l y} {T : Rail M f} {n : ℕ}
variable {R : Roster} {D : Wall.Shape R} {Q : Counter D f}
variable {μ : Mist l y t} {x : Channel l y U V}
variable {S₀ : Theme I} {K : Ac.{0}} [Tensor K]
variable {b : Years K S₀} {i : S₀.Pad U}

open Travel Travel.Plot

variable {w : Bool → Wing hp s f x b i} {d : Bronze M f x b i}

namespace Tour

variable {q : Series hp s x Q} {a : Q.dir.desk.Script}
variable (o : Tour T n μ w d q a) {c k : Cabin}

open Ruler Wedge

abbrev ticketWindow (T : Rail M f) (d : Bronze M f x b i) (c : Cabin)
    (α : qualified (x.hall c)) :=
  window (home f b i) (Bronze.gates M x f c α.val) (d.flight T c α)

abbrev rim (M : Model t hp s l y) (f : Face) (x : Channel l y U V) (c : Cabin)
    (α : qualified (x.hall c)) :=
  M.pics f frame (x.hall c) (summit t f x c).data α.val

include o
lemma rate (c : Cabin) : 0 < d.rate :=
  (o.ready.lifts.passport c ((x.hall c).adeptEp true 1)).pos

lemma legacy [DayLaw] [CastLaw] [CanvasLaw] :
    ∃ n, (home f b i).P.Bench n := by
  obtain ⟨_,_,_,g⟩ := o.ready.age
  exact ⟨_,g.prod.valid.bench .direct⟩

variable [Theme.GrowLaw]

lemma flight_passport (α : qualified (x.hall c)) :
    (home f b i).Passport (mix V (Bronze.gates M x f c α.val))
      (.id _) d.rate (d.flight T c α) := by
  have g := o.ready.climb_passport o.post (o.post.mount c) (o.ready.advance o.post c) α
  simpa only [mul_one] using! g.comp ((o.post.rail.scan (o.mount c)).passport α.val)

lemma flight_scan (c : Cabin) :
    ∃ (H : Graph) (u : H.Map (b.scene U f i.data).seed),
      (homePic f b i).gen.Padded u ∧
      Picture.Scan (fun _ => (homePic f b i).trim u) (rim M f x c)
        (ticketWindow T d c) := by
  obtain ⟨H,u,pad,g⟩ := o.ready.climb_pass o.post (o.post.mount c) (o.ready.advance o.post c)
  exact ⟨H,u,pad, ((o.post.rail.scan (o.mount c)).scans.reindex Subtype.val).comp g⟩

variable [Price.InitialAPI] [BookLaw] [OfficeLaw]

omit [Theme.GrowLaw] in
lemma flight_cost (c : Cabin) (α) :
    Funded V (Bronze.gates M x f c α) (o.fare c α) :=
  o.funded (Roof.single f o.post.valid_tempo 0) (o.post.mount c) α

lemma flight_fits [DayLaw] [CastLaw] [CanvasLaw] {z} (hz : z ∈ f.cone.tube) (α : qualified (x.hall c)) :
    (ticketWindow T d c α).Fits ((home f b i).P.price z)
      (fun j => (Bronze.gates M x f c α.val j).P.price z) d.rate := by
  obtain ⟨_,g⟩ := o.legacy
  exact Funded.fits (o.flight_cost c α.val).crew g hz (o.flight_passport α)

omit [Theme.GrowLaw] in
lemma flight_collect (α : qualified (x.hall c)) :
    (ticketWindow T d c α).collect d.rate (o.fare c α.val) =
      d.rate⁻¹ • o.score c α :=
  (o.flight_cost c α.val).collect _ _

end Tour
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
