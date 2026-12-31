module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Piecing.API
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Patch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.EN.HeatTail
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower

/-! Using the physical reading test. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

open LatticeModifications Period Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField}
  {L : Lines ι E} {i : ι}

open ArithmeticIntersections Meters Real
variable {Λ : Period ι} {A : Lab finiteKit} {z : Watch Λ A}

open EN Digit

variable {B : Base} {N : Sky finiteKit B.R} {T : PlaceTower} {w : ℝ}
    {M : Sky.Screen B N (Physical.script T)}
    {p : Nat.Primes}

private lemma validAt (h : M.Valid Set.univ Physical.rate w)
    (ω : (B.prime p).Eval) {c : Condition} (hc : c.holds (B.sectors ω)) :
    (M.eval ω).GoodAt Physical.rate w c :=
  fun _ _ _ _ r => h.correct (Set.mem_univ _) ω r hc

lemma norm [N.Good] (h : M.Valid Set.univ Physical.rate w) (r : Reading) :
    dist (M.shot r) 0 ^ 2 = w * r.width := by
  let ω : (B.prime ⟨2, Nat.prime_two⟩).Eval := Classical.ofNonempty
  have e := ((validAt (c := .always) h ω trivial).shot r 1).1
  simpa [Sky.Screen.eval, Solar.norm] using! e

private lemma rate (h : M.Valid Set.univ Physical.rate w)
    (ω : (B.prime p).Eval) : HasRate (N.fiber ω) w :=
  fun A => ((N.fiberSun ω).rate_target A).trans (h.rate_eq A)

private lemma path [B.Valid] [B.R.GroupingKit] (ω : (B.prime p).Eval) :
    ∃ q : T.Path p, ∀ n, B.sector p ω _ = (q.place n).val := by
  let q : T.Path p := {
    place _ := ⟨_, B.p_sector p ω _⟩
    restrict h := B.restrict_sector p ω (T.mono h) }
  exact ⟨q, fun _ => rfl⟩

lemma isReading [B.Valid] [B.R.GroupingKit] (h : M.Valid Set.univ Physical.rate w)
    (hE : ∃ n, E = T.K n)
    (r : Reading) (i : E ≤ r.F)
    (ω : (B.prime p).Eval) (v : AbovePrime E p)
    (hv : B.sector p ω E.toLField = v.val) {t : ℝ} (ht : 0 < t) :
    ∃ κ : r.F →+* Cp p,
      (∀ x, κ (GField.incl i x) = algebraMap _ _ (T.cast E v x)) ∧
      (Physical.model (M.eval ω)).IsReading r κ t
        (N.fiberSun ω (dilate t (M.shot r))) := by
  obtain ⟨n, rfl⟩ := hE
  obtain ⟨q, hq⟩ := path (T := T) ω
  have : v = q.place n := Subtype.ext (hv.symm.trans (hq n))
  subst v
  obtain ⟨m, hm⟩ := T.cofinal r.F
  refine ⟨branchEmb T hm (q.place m), fun x => ?_, ?_⟩
  · rw [← path_branchEmb, GField.emb_incl, q.emb_emb]
  · exact Physical.isReading r (t := ⟨t, ht.le⟩) ht hm (q.place m)
      (validAt h ω (hq m)) (rate h ω)

private lemma heard {G : Geo finiteKit} [Split G] [Control G] {D : ALab finiteKit}
    {z : A → D} {x : State G D.lab} {y : State G A} {t : ℝ} (ht : 0 < t)
    (h : ∀ u, t ≤ u →
      dist (listen D z x) (y ⊗ₑ anchor G D.lab u) ^ 2 = u^2 * G.rate D.lab) :
    Heard D z t x y :=
  heat_tail_snd _ _ 0 ht.le h

lemma broadcast [B.Valid] [B.R.GroupingKit] [N.Good] (h : M.Valid Set.univ Physical.rate w)
    (hE : ∃ n, E = T.K n)
    (s : Scale Λ.rat L i) (hz : z.Bits) (W : Band) (hp : Patch T s W) :
    Broadcast T (fun _ ω => Physical.model (M.eval ω))
      (band L Λ i W) z (M.shot (s.read hz W)) := by
  intro p ω v hv gd t ht
  let r := s.read hz W
  obtain ⟨κ, hk, hr⟩ := isReading h hE r s.incl ω v hv ht
  obtain ⟨b, bt, d, bd, md⟩ := hp p v gd κ hk t ht
  refine ⟨b, bt, heard ht ?_⟩
  let S := band L Λ i W
  let D := (S.env b).lab
  have eq : S.digit T v (Physical.model (M.eval ω)) b t =
      (Physical.model (M.eval ω)).read D (catalyst r.a r.b t d) :=
    congrArg ((Physical.model (M.eval ω)).read D) bd
  have : PPower p D := inferInstanceAs (PPower p (Rel (Λ.fin p.val) b))
  rw [eq]
  exact hr D d (z.view b) (fun x => md (z.read x))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair
