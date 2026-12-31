module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Dial
public import OAI.NumberTheory.Langlands.WireSys.Joints
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Hierarchy

/-! Simultaneous cut interpolation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open scoped Ac
open Pulse Filter WireSys

variable {C : Ac} [Tensor C] {S R : WireSys C}
variable {J G : Type} [DecidableEq J] {X : C}
variable (l : Filter G) (r : G → S.Emb S)
variable (ax : Option J → S.Emb R)

/-- A sampler, equipped with an exact reading of R in the secant wire UL. -/
structure Sampler where
  I : Type
  U : UFrame I
  s : I → J → G
  Y : WireSys C
  Q : UL U (fun _ => S) Y
  e : R.Emb Y
  still {X : C} (z : S.pred X) : e (ax none z) = Q.cls (fun _ => z)
  moving (j) {X : C} (z : S.pred X) :
    e (ax (some j) z) = Q.cls (fun i => r (s i j) z)

variable {r ax}

/-- A sampler at this hierarchy. -/
abbrev Samplers (r : G → S.Emb S) (ax : Option J → S.Emb R) (js : List J) :=
  { m : Sampler r ax // Hier (fun _ => l) m.U.f m.s js }

variable {l} [R.Attained] {x : (J → G) → S.pred X}

theorem Dial.simultaneous (hx : Dial l r x) {ι : Type*} (t : ι → Sampler r ax)
    (i₀ : ι) {js : List J} (nd : js.Nodup)
    (hier : ∀ v, Hier (fun _ => l) (t v).U.f (t v).s js) (a : J → G) :
    ∃ y, ∀ v, (t v).e y = (t v).Q.cls (fun i => x (fill js ((t v).s i) a)) := by
  induction js generalizing a with
  | nil =>
    simp only [fill.nil]
    exact ⟨_,fun v => (t v).still (x a)⟩
  | cons j js ih =>
    apply shared_origin i₀
    intro ε hε
    obtain ⟨A,W,q,n,b,p,d,hW,hp⟩ := hx j ε hε
    obtain ⟨nj,nd'⟩ := List.nodup_cons.mp nd
    choose lows hlows using fun k => ih nd' (fun v => (hier v).2) (Function.update a j (b k))
    let K := R.bin (fun k => ax none (p k)) lows
    refine ⟨W, by rwa [← (ax none).mass_eq], R.pick q (ax (some j) d) K, fun v => ?_⟩
    simp only [K, Emb.app_pick, (t v).moving, Emb.app_bin, (t v).still, hlows]
    rw [← UL.cls_bin, ← UL.cls_pick, ← UL.cls_lcyl, ← (ax none).mass_eq]
    apply le_of_tendsto ((t v).Q.tendsto_dist _ _)
    filter_upwards [(hier v).eventually a hp] with i hi
    simpa only [fill.cons, ← fill.update nj] using hi

theorem Dial.interpolate (hx : Dial l r x) {js : List J} (nd : js.Nodup)
    (all : ∀ j, j ∈ js) [Nonempty G] (m₀ : Samplers l r ax js) :
    ∃ y, ∀ m : Samplers l r ax js, m.1.e y = m.1.Q.cls (fun i => x (m.1.s i)) := by
  simpa only [fill.all all] using
    hx.simultaneous Subtype.val m₀ nd Subtype.property (Classical.ofNonempty)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
