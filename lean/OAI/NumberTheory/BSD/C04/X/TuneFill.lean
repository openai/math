module
public import OAI.NumberTheory.BSD.C04.X.Engine
public import OAI.NumberTheory.BSD.C04.X.Search
public import OAI.NumberTheory.BSD.C04.Ambient.Comparison
import OAI.NumberTheory.BSD.C04.X.Outer
import OAI.NumberTheory.BSD.C05.Flags.Scut

noncomputable section

namespace OAI.NumberTheory.BSD.C04.Outer
open ShaFiniteness HeckeWeil.AR Filter

variable {I N γ : Type} {L : N → Type*} {K : Type*}
  [∀ n, RankLat (L n)] [RankLat K]

lemma criterion {u : Ultrafilter I} {k} {S : F K → Prop}
    (π : I → N) (ev : ∀ n, γ → F (L n))
    (r : RLim (uf u) k (fun i => L (π i.2)) K)
    (h : ∀ f, Sp (Specified (Filter.map π u) ev) f →
      RLim.FCapped (uf u) (fun i => f (proj π i)) →
      ∃ y, r.FLim2 (fun i => f (proj π i)) y ∧ S y) :
    FirstCriterion r Prod.fst (fun i => ev (π i.2)) S := by
  rintro ps x hx ⟨A, hA⟩
  let f (n : ℕ × N) : F (L n.2) :=
    (ps n.1).foldr (fun p z => dil p.1 (ev n.2 p.2) ⊔ z) 0
  change ∀ᶠ i in uf u, x i = f (proj π i) at hx
  obtain ⟨y, hy, hS⟩ := h f (sp_fold _ ev ps)
    ⟨0, A, (hx.and hA).mono fun i hi => (congrArg (InCap 0 A) hi.1).mp hi.2⟩
  refine ⟨y, hS, fun s t hst => ?_⟩
  have he (v) : r.lim (fun i => cut (x i) v) = r.lim (fun i => cut (f (proj π i)) v) :=
    r.lim_congr (hx.mono fun i => congrArg (fun z => cut z v))
  rw [he, he]
  exact ⟨(cut_le_scut _ hst).trans (hy.scut_le _),
    (hy.le_cut _).trans ((cut_le_scut _ hst).trans (scut_le_cut ..))⟩

end OAI.NumberTheory.BSD.C04.Outer

namespace OAI.NumberTheory.BSD.C04.X
open C02 Outer ShaFiniteness HeckeWeil.AR Filter RankCircuits.EC

def session (r : SearchRun) : Session where
  I := ℕ × r.I
  u := uf r.u
  free := ⟨Prod.fst, (high r.exhausts).tendsto⟩
  K i := r.K (r.π i.2)
  he := (high r.exhausts).exhausts
  s i := r.s i.2
  pos i := r.pos i.2

lemma closed {N γ : Type} {L : N → Type*} [∀ n, RankLat (L n)]
    (l : Filter N) (ev : ∀ n, γ → F (L n)) :
    TestClosed (Sp (Specified l ev)) where
  zero := Eventually.of_forall fun _ => .zero
  shift hf a := Eventually.mono hf fun _ h => h.shift a
  dil hf a := Eventually.mono hf fun _ h => h.dil a
  sup hf hg := (Eventually.and hf hg).mono fun _ h => h.1.sup h.2

public theorem tune [Search] [ComparisonGap] [DiagramGap] : TuneGap where
  run e curves := by
    -- Choose one session for the finite list.
    choose R hR using (fun b => Search.run b curves)
    refine ⟨fun b => session (R b), fun E hE => ?_⟩
    -- Fix all constants independently of the triple.
    obtain ⟨c, hc, T, first⟩ := e.first E
    obtain ⟨c', hc', T', transfer⟩ := DiagramGap.transfer E (goodPrimes E) c hc T
    refine ⟨c', hc', T', fun b => ?_⟩
    obtain ⟨c₀, h₀, hlaw⟩ := e.law E b

    let r := R b
    let P (n : r.N) := e.pair b (r.K n)
    let z (n : r.N) := e.z E b (r.K n)
    obtain ⟨C, hC, ok⟩ := hR b E hE c₀ h₀ P z (fun n => hlaw (r.K n))

    -- Use the same data, repeated in an outer filter.
    let d := session r
    have hm := mass_pos b
    let M : FirstModel d.u (fun i => e.A b (d.K i)) (fun _ => mass b) :=
      firstModel d.he _ _ (fun _ => hm) ⟨mass b, eventually_map.mpr
        (.of_forall fun i => by rw [(e.pair b (d.K i)).rank_left, mul_one])⟩
    have good : GoodCuts d.u (fun i => e.B b (d.K i)) d.s (fun i => C i.2) :=
      ⟨d.pos, fun i => hC.len_pos i.2, fun i => hC.finite i.2, hC.small.comp snd⟩
    let M' := secondModel d.he good _ hm
    refine ⟨_, good, M', ?_⟩

    -- Comparison and criterion at this combined limit.
    let ev (n : r.N) (a : ProbeGen E b) := (z n).eval a
    obtain ⟨S, hS, p, hp⟩ := ComparisonGap.compare (u := d.u) (π := proj r.π)
      (fun n => P n.2) (closed _ ev) good (restrict_ok ok) hm M M'
    obtain ⟨diagram⟩ := first b d.u d.K Prod.fst (high r.exhausts) M S
      (criterion r.π ev _ hS)
    exact transfer b _ _ S p (fun v _ => hp v) diagram

end OAI.NumberTheory.BSD.C04.X
