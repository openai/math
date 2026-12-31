module

public import OAI.NumberTheory.Langlands.UltraFunctional
public import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.DSeries
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Retrieving bounded charges via a diagonal return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Reclaim

open CategoryTheory Filter Topology

universe u

section

variable {A B : TriCat.{0}} (P : Price A) (Q : Price B) (d : A ⥤ B)

/-- Linear families of bounded charges extend with the same bounds. -/
def Recharge : Prop :=
  ∀ {V : Type u} [AddCommMonoid V] [Module ℝ V]
    (x : V →ₗ[ℝ] (A → ℝ)) (k : V → ℝ),
    (∀ v, IsCharge (x v)) →
    (∀ v a, |x v a| ≤ k v * P.mass a) →
    ∃ y : V →ₗ[ℝ] (B → ℝ), (∀ v, IsCharge (y v)) ∧
      (∀ v b, |y v b| ≤ k v * Q.mass b) ∧ (∀ v a, y v (d.obj a) = x v a)

end

open DG

variable {C : DGCat.{0}} [Stable C] {ι : Type} {U : UFrame ι} [U.CI]
  {K : BUP U (fun _ => C)} [BUP.Law] {P : Price C.triCat}
  (m : K.MatchesNow (fun _ => P))

/-- Signal of one packed charge. -/
lemma pack {k : ℝ} {w : C.triCat → ℝ}
    (hw : IsCharge w) (h : ∀ X, |w X| ≤ k * P.mass X) :
    ∃ z : K.cat.triCat → ℝ, IsCharge z ∧ (∀ X, |z X| ≤ k * m.fare.mass X) ∧
      ∀ (x : K.pre.Obj) {X}, (K.ob x ≅ X) →
        Tendsto (fun i => w (x.1 i)) U.f (𝓝 (z X)) := by
  have b : ∀ᶠ i in U.f, ∀ X, ‖w X‖ ≤ k * ((BUP.series U fun _ => P).d i).mass X :=
    Eventually.of_forall fun _ => h
  have g : K.Descends (fun _ => w) := m.descends (Eventually.of_forall fun _ => hw) b
  exact ⟨_, g.isCharge, g.bound m b, fun _ _ e => g.tendsto_of_iso e⟩

/-- Apply at a matched price to a return R into the bounded ultraproduct.
Only the behavior on objects is needed besides exactness. -/
lemma recharge {B : TriCat.{0}} {Q : Price B} (d : C.triCat ⥤ B)
    (R : B ⥤ K.cat.triCat) (e : TriCat.Exact R)
    (diag : ∀ a, ∃ t, Nonempty (K.ob ⟨fun _ => a, t⟩ ≅ R.obj (d.obj a)))
    (mass : ∀ b, m.fare.mass (R.obj b) = Q.mass b) :
    Recharge.{u} P Q d := by
  intro V _ _ x k h b
  choose z hz bz lim using fun v => pack m (h v) (b v)
  refine ⟨⟨⟨fun v a => z v (R.obj a),?_⟩,?_⟩, ?_, ?_, ?_⟩
  · intro v w
    funext a
    obtain ⟨r,⟨i⟩⟩ := m.valid.exists_rep (R.obj a)
    refine tendsto_nhds_unique (lim (v+w) r i) ?_
    rw [map_add]
    exact (lim v r i).add (lim w r i)
  · intro s v
    funext a
    obtain ⟨r,⟨i⟩⟩ := m.valid.exists_rep (R.obj a)
    refine tendsto_nhds_unique (lim (s • v) r i) ?_
    rw [map_smul]
    exact (lim v r i).const_smul s
  · intro v a b c t
    exact hz v (t.map e)
  · intro v a
    rw [← mass]
    exact bz v _
  · intro v a
    obtain ⟨_,⟨i⟩⟩ := diag a
    exact tendsto_nhds_unique (lim v _ i) tendsto_const_nhds


/-- Reproduce, up to arbitrary error, value, mass and phase band.
Band loosened on both sides. -/
def Playback {A B : TriCat.{0}} (P : Price A) (Q : Price B) (F : B ⥤ A) : Prop :=
  ∀ (w : A → ℝ) (k : ℝ), IsCharge w → (∀ X, |w X| ≤ k * P.mass X) →
    ∀ (X : A) (a l b c ε : ℝ), (P.Ge l X ∧ P.Low b X) → a < l → b < c → 0 < ε →
      ∃ Y, Q.Ioc a c Y ∧ |w (F.obj Y) - w X| < ε ∧ |Q.mass Y - P.mass X| < ε

include m in
lemma playback {B : TriCat.{0}} {Q : Price B} {F : B ⥤ C.triCat}
    (d : Q.Display P F)
    (hit : ∀ X : C.Obj, ∃ (y : ι → B), ∃ t u, Nonempty
      (K.ob ⟨fun i => F.obj (y i),t⟩ ≅ K.ob ⟨fun _ => X,u⟩)) :
    Playback P Q F := by
  intro w k hw h X a l b c ε band al bc ε0
  obtain ⟨y,t,u,⟨e⟩⟩ := hit X
  let s := BUP.series U (fun _ => P)
  let x i := F.obj (y i)
  let p := (⟨x,t⟩ : K.pre.Obj)
  let q := (⟨fun _ => X,u⟩ : K.pre.Obj)
  have sp := (m.stamp p).of_iso e
  have sq := m.stamp q
  have sx : s.Stamp P x X := by
    have mx : m.fare.mass (K.ob q) = P.mass X :=
      tendsto_nhds_unique sq.tendsto_mass tendsto_const_nhds
    have zx : m.fare.Z (K.ob q) = P.Z X :=
      tendsto_nhds_unique sq.tendsto_Z tendsto_const_nhds
    have rx r : m.fare.r r (K.ob q) = P.r r X :=
      tendsto_nhds_unique (sq.tendsto_r _) tendsto_const_nhds
    exact {
      bulk := sp.bulk
      tendsto_mass := mx ▸ sp.tendsto_mass
      tendsto_Z := zx ▸ sp.tendsto_Z
      tendsto_r r := rx r ▸ sp.tendsto_r r
    }
  obtain ⟨z,_,_,lim⟩ := pack m hw h
  have wz : w X = z (K.ob q) :=
    tendsto_nhds_unique tendsto_const_nhds (lim q (Iso.refl _))
  have wx : Tendsto (fun i => w (x i)) U.f (𝓝 (w X)) := by rw [wz]; exact lim p e

  let lo i := P.lower a (x i)
  let hi i := P.upper c (P.upper a (x i))
  have cut := (DSeries.aligned_now sx.bulk).trim
    (s.ge_iff.mp (sx.ge_iff.mpr band.1) a al)
    (sx.low_iff.mpr band.2) bc (Eventually.of_forall fun _ => le_refl 0)
  have ln : Tendsto (fun i => P.mass (lo i)) U.f (𝓝 0) := cut.1
  have hn : Tendsto (fun i => P.mass (hi i)) U.f (𝓝 0) := cut.2.1
  have wt (y : ι → C.Obj) (hy : Tendsto (fun i => P.mass (y i)) U.f (𝓝 0)) :
      Tendsto (fun i => w (y i)) U.f (𝓝 0) :=
    squeeze_zero_norm (fun i => h (y i)) (by simpa using hy.const_mul k)
  let Y i := Q.piece a c (y i)
  have mY : Tendsto (fun i => Q.mass (Y i)) U.f (𝓝 (P.mass X)) := by
    have hx : Tendsto (fun i => P.mass (x i)) U.f (𝓝 (P.mass X)) := sx.tendsto_mass
    have r := (hx.sub ln).sub hn
    rw [sub_zero,sub_zero] at r
    refine r.congr fun i => ?_
    rw [← d.mass, ← P.mass_iso (d.piece a c (y i)).some]
    rw [P.mass_split (P.cut a (x i)), P.mass_split (P.cut c (P.upper a (x i)))]
    unfold Cuts.piece hi lo x
    ring

  have wY : Tendsto (fun i => w (F.obj (Y i))) U.f (𝓝 (w X)) := by
    have r := (wx.sub (wt _ ln)).sub (wt _ hn)
    rw [sub_zero,sub_zero] at r
    refine r.congr fun i => ?_
    rw [← hw.iso (d.piece a c (y i)).some]
    rw [hw (P.cut a (x i)).ext, hw (P.cut c (P.upper a (x i))).ext]
    unfold Cuts.piece hi lo x
    ring
  obtain ⟨i,mi,wi⟩ := ((Metric.tendsto_nhds.mp mY ε ε0).and
    (Metric.tendsto_nhds.mp wY ε ε0)).exists
  exact ⟨Y i,Q.piece_ioc _ _ _,wi,mi⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Reclaim
