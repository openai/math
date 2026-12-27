module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Substitution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Substitute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.PullMass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Substitution.PullResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Counting

/-!
# Bridge on substituted jets; multiplicity count
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof

open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal
open Ports

open Ports.Disk Probe P3 P3.Vol TopologicalSpace ArcCat

variable {U : Opens ℂ} {g : ℂ → ℂ} {d : Closed}

theorem substitution (h : Substitution d U g) : Potential.Substitution U g :=
  Potential.Substitution.of_preconnected h.hol h.conn.isPreconnected h.varies

theorem counts (h : Substitution d U g) (μ : Mass) : Counts d U g μ := by
  have hg := substitution h
  have hd : (disc d).set ⊆ U := h.contains
  let ν : Potential.Mass := ⟨μ.pos, μ.neg⟩
  have i := hg.integrable hd (μ := ν)
    ⟨fun _ h _ => (μ.finite _ h).1, fun _ h _ => (μ.finite _ h).2⟩
  exact ⟨hg.finite_fiber hd, fun w _ hz => hg.order_ne_top w (hd hz),
    i.1, i.2, fun hi => hg.integral_injOn hd hi ν⟩

variable {S : Probe.{0}} [S.Saturated] {B : S.Stone} (q : B.Privacy) (i : Disk.Index)

section

variable {X Y : ArcCat U S}

abbrev putOn (X : ArcCat U S) := Vol.Entire.of X.base

theorem acts_arc (hd : d.set ⊆ U) (p : Chart d) (hp : p.plate.set ⊆ U) (f : X ⟶ Y) :
    (water q i).ActsAt p (X := putOn X) (Y := putOn Y)
      ((expands (chart p).disk hp).map f)
      ((P3.PV.sheaf (prec i) (disc d) hd).map f) := by
  intro A x hx
  rw [loc_iff]
  have h : Prec.Rate _ 0 (raw q x) := hx
  let t := h.fit.choose
  let y : Word (canvas q) (lens q i) p (putOn Y) A :=
    advance ((expands (chart p).disk hp).map f) x
  have e : raw q y =
      Prec.act _ _ (P3.PV.aj (chart p) hp f) (raw q x) := by
    funext n j
    change _ = (P3.PV.aj (chart p) hp f n ≫ Ban.π _ j).hom (x n)
    erw [P3.PV.aj, Jensen.jet_π, Ban.sum_hom, RAb.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold Jensen.toe
    split
    · rfl
    · rfl
  have hf : Prec.Fit _ (raw q y) ((P3.PV.chart (prec i) (chart p) hp).map f t) := by
    rw [e]
    exact h.fit.choose_spec.act (P3.PV.aj_good _ hp f)
  refine (Prec.rate_loc hf.1).mono fun a ha => ⟨ha,
    (Prec.put_eq (over p) ha _ (hf.pull a)).trans ?_⟩
  exact ((Prec.push (prec i) (over p) (putOn Y)).natural _ _).symm.trans
    (congrArg _ (RAb.congr_apply (P3.PV.ι_sheaf _ hd (over p) hp f) t).symm)

end

variable {X Y : ArcCat ⊤ S}

abbrev top_expands (d : Closed) (f : X ⟶ Y) : ℕ → (X.base ⟶ Y.base) :=
  (expands (U := ⊤) (disc d) (fun _ _ => trivial)).map f

def Expands (f : X ⟶ Y) (a : Closed → ℕ → (X.base ⟶ Y.base)) : Prop :=
  ∀ d : Closed, 0 < d.r → top_expands d f = a d

abbrev O (d : Closed) := P3.PV.sheaf (S := S) (prec i) (disc d)
  (U := ⊤) (fun _ _ => trivial)

theorem acts (p : Chart d) (f : X ⟶ Y) {a} (ha : Expands f a) :
    (water q i).ActsAt p (X := putOn X) (Y := putOn Y)
      (here p a) ((O i d).map f) := by
  unfold here
  erw [← ha _ p.pos]
  exact acts_arc (U := ⊤) q i (fun _ _ => trivial) _ (fun _ _ => trivial) f

abbrev pullO (hd : d.set ⊆ U) (hg : AnalyticOnNhd ℂ g U) :=
  ArcCat.pull hg ⋙ P3.PV.sheaf (S := S) (prec i) (disc d) hd

theorem acts_after (hd : d.set ⊆ U) (hg : AnalyticOnNhd ℂ g U)
    (p : Chart d) (hp : p.plate.set ⊆ U) (f : X ⟶ Y) {a} (ha : Expands f a) :
    (water q i).ActsAt p (X := putOn X) (Y := putOn Y)
      (after p g a) ((pullO i hd hg).map f) := by
  have he : after (B := gBoard q ℂ) p g a =
      ((expands (chart p).disk hp).map ((ArcCat.pull hg).map f) :
        ℕ → (X.base ⟶ Y.base)) := by
    funext n
    unfold after
    erw [← ha _ zero_lt_one]
    congr 1
    change _ = ∑ k ∈ Finset.range (n+1),
      tcoef g d.c k n • f.raw ⟨g d.c, trivial⟩ k
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [top_expands, expands_apply]
    simp only [Complex.ofReal_one, one_pow, one_smul]
    rfl
  rw [he]
  exact acts_arc q i hd _ hp _

theorem expands_entire {X Y : Vol.Entire (Ban ℂ S)} (f : X ⟶ Y) :
    Expands ((ofEntire ⊤).map f) (fun d => (canvas q).shift f d.c d.r) := by
  intro d _
  exact expands_ofEntire ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof
