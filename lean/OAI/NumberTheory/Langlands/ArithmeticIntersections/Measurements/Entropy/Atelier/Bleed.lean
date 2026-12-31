module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Operation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Budget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Certified
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Sides
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Spark

/-!
# Economy of a side batch
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

variable {lens : Unit} [Observer lens]

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Thin Filter
open scoped RealInnerProductSpace ENNReal Topology Classical
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]

variable {sp : File V → Prop} {rigid : Bool} {e : ℝ} {o : Pole}

def hub (o : Pole) : Post := ⟨0,o⟩


def AtRest (o : Pole) (s : Raster V L) (x : Code L) (e : ℝ) :=
  Ready (fun σ _ => s σ) {⟨hub o,x,e⟩}

lemma rest [SaveAPI] {a : Bundle V} (sep : a.file.q.Separates) (h : a.Ready rigid o e)
    {ρ} (r : a.file.A.Realizes ρ) :
    AtRest o (a.page ρ) a.port.code e := by
  let x : CastList a.file Unit :=
    ⟨fun _ => _,fun _ => _,fun _ => _,a.file.q-{a.port},
      by rw [add_comm]; simp [roll_eq,a.mem], fun _ => h.resp, fun _ => ⟨h.back.1,by simp⟩⟩
  have g := (x.standby sep r).lift (-Dial.clock ρ a.port.y)
  simp [roll_eq,Cast.lift,x,Actor.lift,Post.lift,CastList.actor] at g
  rw [show Dial.clock ρ a.port.y + - Dial.clock ρ a.port.y = 0 by abel] at g
  exact g

omit [Nonempty L] in
lemma AtRest.product {M : Type} [Finite M] {s : Raster V L} {t : Raster V M} {x y c}
    (h : AtRest o s x e) (k : AtRest o t y c) :
    AtRest o (fun σ => (s σ).both (t σ)) (x.pull Prod.fst ⊔ y.pull Prod.snd) (e+c) := by
  have g := Ready.both h k
  simp [Cast.both,Cast.pull,Actor.pull] at g
  exact g.merge


variable [SaveAPI] {s : Raster V L} {x : Code L}

open Multiset

def shopView (o : Pole) (s : Raster V L) (l : Multiset (Side V L)) (n : ℕ) : Raster V L :=
  fun σ => s σ ⊔ bundlePost o l (σ n)

/-- Shop stack, mid-step energy floor. -/
structure Floor (o : Pole) (s : Raster V L) (x : Code L) (e : ℝ) : Prop where
  sound : Sound (fun σ _ => s σ)
  pin : Pin (fun σ _ => s σ) (hub o) x
  le : e ≤ energy (fun σ _ => s σ) (hub o) x

lemma bleed (h : AtRest o s x e) (l : Multiset (Side V L)) (le : ∀ i ∈ l, i.y ≤ x)
    {n} (f : Scale.Uses n s) :
    Floor o (shopView o s l n) x (e - (l.map Side.cost).sum) := by
  let A : Stack V L := fun σ _ => s σ
  let P := bundlePost o l
  have k := parcel (b := hub o) l le
  have a := Ready.sound h
  have fx : Fresh A (hub o) n := ⟨fun _ _ v => funext fun _ => f v, fun _ _ _ => rfl⟩
  have eq : (fun σ _ => shopView o s l n σ) = append A (hub o) P n := by
    funext σ d; simp [shopView,append,Desk.attach,deliver,hub,P,A]
  constructor <;> rw [eq]
  · exact k.append_sound a
  · exact (Ready.pin h).more le_append
  have q : CanMove A (hub o) x P P 1 (l.map Side.cost).sum := k.canMove a
  linarith [q.bound k.toSafe zero_le_one h fx]

omit [SaveAPI] in
lemma unveil (h : Floor o s x e) {n} (f : Scale.Uses n s) :
    ∃ c, e ≤ c ∧ ∀ d, Tendsto (fun σ =>
      (s σ ⊔ axis x (o.sign * σ n + d * o.sign)).rate -
      (s σ ⊔ axis x (o.sign * σ n)).rate) through (𝓝 (d*c)) := by
  let c := energy (fun σ _ => s σ) (hub o) x
  have q t (ht : 0 ≤ t) : Tendsto (fun σ =>
      (s σ ⊔ axis x (o.sign * t)).rate - (s σ).rate) through (𝓝 (t*c)) := by
    simpa [increment,query,Post.send,Post.time,hub,c] using h.pin.tends h.sound (d := t) ht
  refine ⟨c,h.le,fun d => tends_fresh n (fun σ t =>
      (s σ ⊔ axis x (o.sign*t + d*o.sign)).rate - (s σ ⊔ axis x (o.sign*t)).rate)
      (fun _ _ k => by simp only [f k]) ?_⟩
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (-d)] with t ht k
  simpa only [show o.sign*t + d*o.sign = o.sign*(t+d) by ring,
    sub_sub_sub_cancel_right,add_mul,add_sub_cancel_left] using
    (q (t+d) (by linarith)).sub (q t ht)


omit [Nonempty L] [SaveAPI] in
lemma AtRest.face (h : AtRest o s x e) (w : View V) :
    w.Face s V.ap (-o.axis) x := by
  have f : focus (fun σ _ => s σ) 0 = s := by funext; simp [focus,Raster.vert,plate]
  simpa [View.Silent,hub,f] using Ready.back h w

omit [SaveAPI] in
lemma AtRest.done (h : AtRest o s x e) (l : Multiset (Side V L))
    {i} (m : i ∈ l) (le : i.y ≤ x) (n) :
    i.Done o (shopView o s l n) := by
  intro w
  refine (i.finish (Ready.pin h) le n w).more (w.free ?_)
  intro σ
  simp [focus,Raster.vert,hub,plate,append,Desk.attach,deliver,shopView]
  exact le_sup_of_le_right (Multiset.le_sup (Multiset.mem_map.mpr ⟨i,m,rfl⟩))

omit [SaveAPI]

/-- Supply of new entropy. -/
abbrev bobbin (V : Venue) (L : Type) [Finite L] [Nonempty L] (o : Pole) (c : ℝ) : Bundle V where
  file := {
    A := Frame.seq 1
    L := L
    q := Rod.post (o.sign • c • Dial.tick 0) (info id) ::ₘ {Rod.post 0 (info id)}
    cap := 0
  }
  port := Rod.post (o.sign • c • Dial.tick 0) (info id)
  mem := by simp
  axial := rfl

variable {c : ℝ}

lemma bobbin_made : Generated sp (bobbin V L o c).file :=
  .ordinary _ (Frame.total_seq _) (fun _ _ h => h _ (bobbin V L o c).mem)
    (by simp [bobbin,Literal.Quiver.cost,Rod.cost,Rod.post,Rod.bare])

lemma behind (a : Bundle V)
    (hold : (a.file.q - {a.port}).Holds 0 a.port.code)
    (i : a.file.A.C) (p : 0 < c) (e : a.port.y = o.sign • c • Dial.tick i) :
    a.file.Back rigid (a.file.q - {a.port}) a.port o := by
  have tend (ρ) :
      Tendsto (fun σ => (a.port.y (σ ∘ ρ) - (0 : Dial _) (σ ∘ ρ))*o.sign) through atTop := by
    convert (Scale.tendsto_coord (ρ i)).const_mul_atTop p using 1
    rw [e]; funext; cases o <;> simp [Dial.tick,Pole.sign]
  exact ⟨fun _ _ => ⟨_,hold,tend _⟩, fun _ => ⟨_,fun _ _ => ⟨hold,tend _⟩⟩⟩

lemma bobbin_ready (p : 0 < c) : (bobbin V L o c).Ready rigid o (log (Nat.card L)) := by
  let a := bobbin V L o c
  have tail : a.file.q - {a.port} = {Rod.post 0 (info id)} := by simp [a,bobbin]
  refine ⟨⟨a.mem,a.axial,rfl,fun ρ _ d => ?_⟩,?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [((Scale.tendsto_coord (ρ 0)).const_mul_atTop p).eventually
      (eventually_ge_atTop (max (-d) 0))] with σ h
    change max (-d) 0 ≤ _ at h
    have k t (pos : 0 ≤ t) :
        (axis (V := V) (L := L) (info id) 0 ⊔ axis (info id) (o.sign*t)).rate =
          t * log (Nat.card L) := by

      rw [← show sparkCode L = info id from rfl, axis_eq,axis_eq,rate_pair_spark]
      simp [abs_of_nonneg pos]
    simp [Literal.Quiver.moved,File.pad,Dial.tick]
    rw [max_le_iff] at h
    rw [mul_comm d o.sign,← mul_add,k _ (by linarith),sup_comm,k _ h.2]
    ring
  · exact behind a (by
      rw [tail]
      intro _ _ h
      exact h (Rod.post 0 (info id)) (mem_singleton.mpr rfl) rfl rfl) 0 p rfl


end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
