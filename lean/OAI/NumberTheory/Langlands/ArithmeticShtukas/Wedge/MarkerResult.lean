module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Marker
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Marker.OK.Earning
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Replate.Medal
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# The marker pricing principle

Put together the local rewards and rank-limit principle to complete
the proof of the principle (conditional upon underlying APIs).
-/

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open _root_.CategoryTheory DG LatticeModifications Filter Topology

namespace Marker.OK

variable {G : DG.Graph} {T : Type} [SmallCategory T] [Preadditive T]
  [Linear ℚ T] {K : Shape} {p : Sheet G T} {r : Rees.Curtain T K}
  {v : Marker K} {k c : ℝ} (hv : v.OK k c)
  {q : Challenge G} (hq : q.OK) (hp : p.Clear r)
  [BUP.Law] {I : Type} {U : UFrame I} [U.CI]

include hv hq hp

lemma accept (b : Replate U p.Q)
    (x : ∀ i, G.Rep (Diag K (b.M i).C))
    (d : ∀ i, p.Draw r (b.Y i) (b.A i) (x i)) :
    ∃ z, (v.recorder q p r).has b.hearth b.issue z ∧
      Tendsto (fun i => v.val (b.M i) (b.mg i) (q.val (x i))) U.f (𝓝 z) := by
  obtain ⟨w,h,e⟩ := b.medal x d hp
  have m := Metal.matchesNow U b.M
  let : Stable b.L.pre := m.valid.pre_stable
  refine ⟨v.val b.E b.eg (b.L.q.comp (q.val w)), ?_, ?_⟩
  · refine ⟨foil b.eg, 1, foil_good b.eg, _, e, ?_⟩
    rw [one_smul]
    exact hv.iso b.E b.eg (hq.post _ (b.L.q.post K).exact w).some
  · refine (hv.limit b.M b.mg b.L m b.eg (q.val w)).congr (fun i => ?_)
    exact hv.iso (b.M i) (b.mg i)
      ((hq.post _ ((b.L.eval i).enh.post K).exact w).some.symm ≪≫
        (hq.iso (h i).some).some)

variable [BoardLaw] [MintLaw] [MoritaLaw]

lemma accept_limit {a x} (hx : (v.recorder q p r).owns a x)
    (b : I → p.Q.Test → ℝ) (y : I → Weight)
    (hy : ∀ i, (v.recorder q p r).owns (b i) (y i))
    (ha : ∀ t, Tendsto (fun i => b i t) U.f (𝓝 (a t))) :
    Tendsto y U.f (𝓝 x) := by
  choose H Y h e using hy
  have lim (t) : Tendsto (fun i => p.Q.ranks (Y i) t) U.f (𝓝 (a t)) :=
    (ha t).congr (fun i => congrFun (e i).symm t)
  let B : Replate U p.Q :=
    { H := H
      A i := (H i).mint
      good i := (H i).master.toGood
      Y := Y
      limits t := ⟨_,lim t⟩ }
  choose w d f using fun i => hv.master hq hp (h i)
  obtain ⟨z,hz,lz⟩ := hv.accept hq hp B w d
  have eq : a = p.Q.ranks B.issue :=
    funext (fun t => tendsto_nhds_unique (lim t) (B.issue_limit t))
  obtain ⟨_,_,h0,e0⟩ := hx
  rw [hv.unique hq hp (e0.trans eq) h0 hz]
  exact lz.congr (fun i => (f i).symm)

lemma result : (v.recorder q p r).OK k c where
  awards := hv.awards hq hp
  transfers := {
    join := hv.join hq hp
    scale := hv.scale hq hp
    limit hx _ U ci := by
      let : UFrame.CI ⟨U⟩ := ⟨ci⟩
      exact hv.accept_limit hq hp (U := ⟨U⟩) hx }
  iso := reward_iso
  move hx := hv.move hq hp hx

end Marker.OK

public theorem markerLaw [BoardLaw] [MintLaw] [MoritaLaw] [BUP.Law] : MarkerLaw where
  ok hp _ _ _ hv _ hq := hv.result hq hp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
