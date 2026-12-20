module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Packet
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.SheafCodes.Vanishing
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.EndpointCode
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Project
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Support

/-!
# Synthesizing an approximation

Inputs: a packet of carriers, a code setup with interpolation margin,
and the endpoint sampling theorem. We approximate simultaneously all
members of the packet, after arbitrarily large Frobenius. The result here
is still for abstract operators; we turn these into matrices later.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Carrier Coding Endpoint Filter

variable {k : Type} [Field k] {d : ℕ} {U : Panel k d}

namespace DeformationData

def overhead (D : DeformationData U) (c : ℤ) :=
  U.cost 3 + D.A.cost 3 + D.S.cost 3 + D.S.cost c

def ceiling (D : DeformationData U) (A : ℕ) (q : Setup d) :=
  let j := q.jetLength D.cost
  let a := (j + q.m)^A
  a * (j * a * q.P^2)

end DeformationData

variable [Fact (ringChar k).Prime]
  {D : DeformationData U} {n r : ℕ} {c : ℤ}
local notation "p" => ringChar k
variable (q : Setup d)

abbrev Panel.pushedCode (U : Panel k d) (q : Setup d) (G : U.X.TB (Fin r)) (e : ℕ) :=
  U.code q (U.pushed G e q.m)

namespace Dilation.Eval

variable {L : Dilation k d} {R : U.Path} (E : L.Eval R)
  {G : L.X.TB (Fin r)}

lemma covered {j a : ℕ} {hj : 0 < j} {T : Templates R hj q.mpos c a}
    {g : L.X.Gerb} (hg : G.Charge g) (kill : g ^ n = 1)
    (h : L.F.PointedTB G) (hr : 0 < r)
    (hs : Samples R hj q.mpos T n (E.fiber.gerbMap g)) :
    ∀ᶠ e : ℕ in atTop, p ^ e ≡ 1 [MOD n] →
      T.Covers (r * (p^e)^3) (E.cornerSlice q G e j) := by
  have : NeZero r := ⟨hr.ne'⟩
  filter_upwards [hs _ (hg.pull E.fiber)] with e he heq
  have t := he heq _ _ (by rw [← map_pow, kill, map_one]) (hg.pull _)
    (by rw [← Scheme.Hom.gerbMap_comp, E.closed]) (E.pull_onJet _)
  rw [Fintype.card_fin] at t
  exact covers_equiv t (E.sliceEquiv q h e j).symm

structure Stable (E : L.Eval R) (q : Setup d) (G : L.X.TB (Fin r)) (e : ℕ) : Prop where
  fiber : (U.pushedCode q (E.onFiber G) e).Good q (r * (p ^ e)^2)
  slice {j : ℕ} (hj : 0 < j) :
    (E.sliceCode q (L.pushed q G e) hj).Good q (j * (r * (p ^ e)^3))
  iter {j : ℕ} (hj : 0 < j) :
    (U.pushedCode q (E.onFiber G) e).Iter q (j*p^e) (E.sliceCode q (L.pushed q G e) hj)

lemma stable [IsAlgClosed k] [PushGood] [Extraction]
    (h : L.F.PointedTB G) (hr : 0 < r) (hu : U.Supports q 3) :
    ∀ᶠ e in atTop, E.Stable q G e := by
  filter_upwards [Panel.pushed_good (h.pull E.flag_fiber) hr q.mpos] with e he
  have t {j} (hj : 0 < j) := Panel.Path.iter_code he hu (E.iter q h e hj)
  refine ⟨(he.code hu).2, fun {j} hj => ?_, fun hj => (t hj).2⟩
  convert! (t hj).1.good using 1
  ring

end Dilation.Eval

namespace DeformationData.Packet

variable [IsAlgClosed k] [PushGood] [DilateVanish] [Extraction]
  (B : D.Packet n) (x : Extractor k q)

lemma reach (hu : U.Supports q 3) (ha : D.A.Supports q 3)
    (hs : D.S.Supports q 3) (hc : D.S.Supports q c)
    {a : ℕ} (T : Templates D.path (q.jetLength_pos D.cost) q.mpos c a)
    (i : Fin n)
    (sample : ∀ s, Samples D.path _ _ T n ((B.T.σ s).fiber.gerbMap (B.g i))) :
    ∀ᶠ e : ℕ in atTop, p ^ e ≡ 1 [MOD n] →
      (U.pushedCode q (B.GU i) e).Good q (B.r * (p^e)^2) ∧
      App (T.catalog x) (9/q.N) (x.out (U.pushedCode q (B.GU i) e)) := by
  have h := B.pointed i
  have hA := h.pull B.T.φ.flag_fiber
  have hU := hA.pull D.flag
  filter_upwards [
    Panel.pushed_good hU B.pos q.mpos,
    B.T.ready_frob q _ (h.vb 1).vb,
    B.T.φ.stable q h B.pos ha,
    eventually_all.mpr fun s => (B.T.σ s).stable q h B.pos hs,
    eventually_all.mpr fun s =>
      (B.T.σ s).covered q (B.charge i) (B.killed i) h B.pos (sample s)
  ] with e good ready stable σ cover he
  have gu := (good.code hu).2
  have v : B.T.Ready q (B.L.pushed q (B.G i) e) :=
    ready _ (h.vb _).vb (h.thick _)

  have inbound (s) := (σ s).slice (q.jetLength_pos D.cost)
  have travel := v.app x stable.slice inbound
    (fun s => T.catalog_app x hc (inbound s) (cover s he))
  have fiber := x.iter stable.fiber (stable.iter (B.T.long_pos q)) travel
  obtain ⟨g,hg⟩ := D.project_code q e (hA.pb D.flag _)
  exact ⟨gu, fiber.near (x.hom stable.fiber gu g (fun b => (hg b).1)) (le_of_eq (by ring))⟩

/-- Simultaneous approximation for all members of the packet. -/
theorem synthesis {A : ℕ} (ab : Abundant D.path D.line c A) (h : D.overhead c ≤ q.c) :
    ∃ C : Catalog k q.Λ, C.size ≤ D.ceiling A q ∧
      ∃ᶠ e in atTop, ∀ i,
        (U.pushedCode q (B.GU i) e).Good q (B.r * (p^e)^2) ∧
        App C (9/q.N) (x.out (U.pushedCode q (B.GU i) e)) := by
  unfold overhead at h
  have hc := D.S.supports c q (by omega)
  obtain ⟨T,hT⟩ := ab (q.jetLength_pos D.cost) q.mpos n B.n_pos B.prime_to
    (fun i : Fin n × Fin B.T.e => (B.T.σ i.2).fiber.gerbMap (B.g i.1))
    (fun _ => B.admissible ..)
  have hf : ∃ᶠ e : ℕ in atTop, p ^ e ≡ 1 [MOD n] :=
    frequently_atTop.mpr fun m =>
      ⟨n.totient * m, Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr B.n_pos), by
        simpa only [pow_mul, one_pow] using (Nat.ModEq.pow_totient B.prime_to).pow m⟩
  refine ⟨_, T.catalog_size x hc, hf.mp ?_⟩
  filter_upwards [eventually_all.mpr fun i =>
    B.reach q x (U.supports 3 q (by omega)) (D.A.supports 3 q (by omega))
      (D.S.supports 3 q (by omega)) hc T i (fun s => hT (i,s))] with e he hn i
  exact he i hn

end DeformationData.Packet
end OAI.AlgebraicGeometry.FunctionFieldBSD
