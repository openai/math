module

public import OAI.NumberTheory.Langlands.AG.Anchor
public import OAI.NumberTheory.Langlands.AG.Convergence
import OAI.NumberTheory.Langlands.AG.HeightTransport
import OAI.NumberTheory.Langlands.AG.RowRing
import OAI.NumberTheory.Langlands.AG.VLine.Clear
import OAI.NumberTheory.Langlands.AG.Ops

/-! # Anchor proof -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Filter VHeight

variable {k : Type} [Field k] {X : Space k} {G : GD X} {t : Parameter G}

lemma VHeight.verdant_ofDiv [ChartedAPI k] (hx : Charted X) (d : VDiv t) :
    Verdant (ofDiv t d) := by
  refine ⟨regular_ofDiv d, fun p => ?_⟩
  induction d with | div L =>
  obtain ⟨A, x, h, hy, ⟨e⟩⟩ := hx.framed_chart L.line.val p
  obtain ⟨n, a, hc⟩ := L.exists_clears e
  rw [← range_ptMap_ofPoint] at hy
  refine ⟨_, _, h.etale, hy, 1, n, Nat.one_pos, ?_⟩
  rw [one_smul]
  let s : (unit (Spec A)).Sec :=
    ⟨fun y => y.hom a, by rintro A B y _ _ rfl; rfl⟩
  refine ByList.singleton s ?_
  intro B y hv
  have ht : B.Bears (t.val (X.map y x)) _ := ⟨hv, rfl⟩
  have b := hc.bears B y rfl ht
  rw [← nsmul_eq_mul] at b
  exact ⟨b.1, b.2.symm⟩

lemma VHeight.Visible.regular {h : VHeight t} (hv : Visible h) : Regular h := by
  rcases hv with v | ⟨d, rfl⟩
  · exact v.regular
  · exact ⟨(regular_ofDivR d).ext, (regular_ofDivR d).unit⟩

lemma Spot.Converges.add [ChartedAPI k] {hx : Charted X} {w : Spot t}
    {h h' : VHeight t} (a : Converges hx w h) (b : Converges hx w h') :
    Converges hx w (h + h') := by
  have e (u : Spot t) : u.eval (h + h') = u.eval h + u.eval h' := add_div ..
  unfold Converges
  simp_rw [e]
  exact Tendsto.add a b

lemma Spot.Converges.smul [ChartedAPI k] {hx : Charted X} {w : Spot t}
    {h : VHeight t} (a : Converges hx w h) (r : ℝ) :
    Converges hx w (r • h) := by
  have e (u : Spot t) : u.eval (r • h) = r * u.eval h := mul_div_assoc ..
  unfold Converges
  simp_rw [e]
  exact Tendsto.mul tendsto_const_nhds a

variable [ChartedExtra k] [AmpleAPI]

lemma Spot.converges_visible [ChartedAPI k] (hx : Charted X)
    (w : Spot t) [IsAlgClosed w.A.K] {h : VHeight t}
    (hv : Visible h) : Converges hx w h := by
  rcases hv with v | ⟨d, rfl⟩
  · exact converges_verdant hx w v
  · induction d using RealCoeff.inductionOn with
    | of' d =>
      rw [ofDivR_of]
      refine converges_verdant hx w ?_
      have v := verdant_ofDiv hx d
      exact ⟨⟨v.regular.ext, v.regular.unit⟩, v.loc⟩
    | add a b ha hb => rw [map_add]; exact ha.add hb
    | smul r a ha => rw [map_smul]; exact ha.smul r

lemma anchorAPI [ChartDimAPI k] [TapLiftAPI k] : AnchorAPI k where
  test {X G t} hx K _ τ hτ pτ {C} hc {S} hs test A x nx hp he := by
    obtain ⟨B, ⟨e⟩, _⟩ := A.extend_algClosed
    let y := X.map e.r x
    have ny : t.val y ≠ 0 := by unfold y; rw [← t.map]; exact e.ne_r nx
    have eq := (regular_scalar t).ext e x nx ny
    let w : Spot t := ⟨B, y, ny, hp.trans_eq eq⟩
    have : IsAlgClosed w.A.K := ‹IsAlgClosed B.K›
    have we : w.A.center w.x ∈ C := by
      have : w.A.center w.x = A.center x := e.closed x
      rwa [this]
    let f (u : Spot t) (h : {h : VHeight t // h.Visible}) := u.eval h.val
    have ever : Tendsto f (Spot.fence hx w) (nhds (f w)) := tendsto_pi_nhds.mpr
      fun h => Spot.converges_visible hx w h.property
    have hw : f w ∈ S := by
      by_contra hn
      obtain ⟨z, nz, pz, nz', ez, cz⟩ := Spot.realize (hx := hx)
        (ever (hs.isOpen_compl.mem_nhds hn)) hc we K τ hτ pτ
      apply nz'
      change (fun h => h.val K ⟨z, nz⟩ / K.val (K.ι (t.val z))) ∈ S
      simp_rw [ez]
      exact test z nz ez cz
    refine (show (fun h : {h : VHeight t // h.Visible} => h.val A ⟨x, nx⟩ / scalar t A ⟨x, nx⟩) = f w from funext fun h =>
      congrArg₂ (· / ·) (h.property.regular.ext e x nx ny) eq).symm ▸ hw

end OAI.NumberTheory.Langlands.AG
