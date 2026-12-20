module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Pixel
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Append
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.WordSplit
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cat
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal

/-!
# Fresh probes for pixels

* Can build a two-anchor telescope.
* In any mode the probe column on display vanishes on old anchors
  and has prescribed covariance links there (`focus`).
* In all-H mode can take "old anchors" to include the V anchor (`bright`).
* In all-V mode remove the H anchors from display. On this intermediate
  geometry the probe column doesn't depend on the pixel, and neither
  does its variance.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Cfg

variable {Ω : Samples} {g : SiteGeo Ω}

theorem spot (g : SiteGeo Ω) : Nonempty (Spot g) := by
  obtain ⟨a, ha⟩ := (g.eventually_enlarge g.B 0).exists
  let A : Geo.Append g (id : Unit → Unit) :=
    ⟨g.B, 0 + a • 1, 0, g.B_color, by constructor <;> simp, by constructor <;> simp, ha⟩
  refine ⟨⟨A.geo, A.extension, Sum.inr (), fun i => ⟨i, rfl⟩, ?_, ?_, ?_⟩⟩
  · exact fun i => Sum.inl_ne_inr
  · intro ω i
    rw [Geo.cov, Geo.base_zero]
    change g.B i () + 0 = _
    rw [add_zero]
  · intro ω
    rw [Geo.cov, Geo.base_zero]
    exact add_zero _

public theorem Geo.cov_allWord (g : SiteGeo Ω) {C : Type} [Fintype C] (ω : C → Ω) :
    (g.allWord C).cov 0 ω = HMat.blockDiag (fun j => g.cov 0 (ω j)) :=
  Geo.cov_word_zero g (.refl C) ω

theorem B_apply (g : SiteGeo Ω) {C : Type} [Fintype C] [DecidableEq C] (j i k) :
    (g.allWord C).B (j,i) k = if j = k then g.B i () else 0 :=
  g.word_B_apply (.refl C) (j,i) k

namespace Telescope

public theorem nonempty (g : SiteGeo Ω) : Nonempty (Telescope g) := by
  obtain ⟨a⟩ := spot g
  obtain ⟨b⟩ := spot a.new
  exact ⟨⟨a,b⟩⟩

variable (t : Telescope g)

theorem back (ω : Ω) (i j) :
    (t.gazer.cov 0 ω).mat (t.second.step.pe.anc i) (t.second.step.pe.anc j) =
      (t.first.new.cov 0 ω).mat i j := by
  rw [← t.second.step.cov_eq, HMat.mat_select, QMat.mul_adj_select_apply,
      QMat.select_mul_apply]

public theorem v_diag (ω : Ω) :
    (t.gazer.cov 0 ω).mat t.v t.v = t.first.new.X.mat t.first.anchor t.first.anchor := by
  rw [v, t.back, t.first.fixed]

variable {κ : Type} {G : QGroup}

open scoped Classical in
def fired (c : Cfg G κ) : t.gazer.I := if c.IsH then t.h else t.v

theorem fresh (c : Cfg G κ) (i) : t.step.pe.anc i ≠ t.fired c := by
  unfold fired
  split
  · exact t.second.fresh _
  · exact t.second.step.pe.anc.injective.ne (t.first.fresh _)

theorem cross (c : Cfg G κ) (i) (ω : Ω) :
    (t.gazer.cov 0 ω).mat (t.step.pe.anc i) (t.fired c) = g.B i () := by
  change (t.gazer.cov 0 ω).mat
    (t.second.step.pe.anc (t.first.step.pe.anc i)) _ = _
  unfold fired
  split
  · rw [h, t.second.cross, ← QMat.select_mul_apply, t.first.step.B_eq]
  · rw [v, t.back, t.first.cross]

variable {C : Type} [Fintype C]

section
variable {t} (d : Ctx (t.pins C))

public theorem glow_at (c : C → Cfg G κ) (j i) :
    glow d c (d.incl.anc (j, i)) = flash t.v t.h (c j) i :=
  d.incl.anc.injective.extend_apply _ _ _

public theorem glow_off (c : C → Cfg G κ) (i) (hi : i ∉ Set.range d.incl.anc) :
    glow d c i = 0 :=
  Function.extend_apply' _ _ _ hi

theorem glow_prop (p : Cfg G κ → Prop) (hp : p 0)
    (c : C → Cfg G κ) (hc : ∀ i, p (c i)) (i) : p (glow d c i) := by
  by_cases h : i ∈ Set.range d.incl.anc
  · obtain ⟨⟨j,i⟩,rfl⟩ := h
    rw [glow_at, flash, ← fired]
    split
    · exact hc j
    · exact hp
  · rw [glow_off d c i h]; exact hp

public theorem glow_h (x : QCol C) (i) :
    (glow d (allH (G := G) (ι := κ) x) i).IsH :=
  glow_prop d _ trivial _ (isH_allH x) i

public theorem glow_v (x : QCol C) (i) :
    (glow d (allV (G := G) (ι := κ) x) i).Stationary :=
  glow_prop d _ (.inl rfl) _ (fun _ => .inr ⟨_, rfl⟩) i

end

def light (c : C → Cfg G κ) : C ↪ C × t.gazer.I :=
  ⟨fun j => (j, t.fired (c j)), fun _ _ h => congr_arg Prod.fst h⟩

variable (U : Ultrafilter κ)

theorem glow_probe {t : Telescope g} (d : Ctx (t.pins C)) (c : C → Cfg G κ) :
    probe U (glow d c) = (QMat.select d.incl.anc).adj *
      ((QMat.select (t.light c)).adj * probe U c) := by
  refine QMat.ext fun i j => ?_
  rw [probe_apply]
  by_cases hi : i ∈ Set.range d.incl.anc
  · obtain ⟨w,rfl⟩ := hi
    rw [PinEmb.push_at]
    by_cases h : w ∈ Set.range (t.light c)
    · obtain ⟨k,rfl⟩ := h
      rw [PinEmb.push_at, probe_apply]
      exact congrArg (value U) ((glow_at d c k _).trans (ite_eq_left rfl))
    · rw [PinEmb.push_off _ _ _ _ h]
      obtain ⟨k,w⟩ := w
      rw [glow_at, flash, ← fired, ite_eq_right (show w ≠ t.fired (c k) from
        fun he => h ⟨k, by subst w; rfl⟩)]
      rfl
  · rw [glow_off _ _ _ hi, PinEmb.push_off _ _ _ _ hi]; rfl

public structure Focus {g' : SiteGeo Ω} (e : g'.Ext t.gazer) (d : Ctx (t.pins C))
    (c : C → Cfg G κ) (ω : C → Ω) (x : QCol C) (u : QCol (C × t.gazer.I)) : Prop where
  probe : probe U (glow d c) = (QMat.select d.incl.anc).adj * u
  fresh : QMat.select (e.pe.repeat C).anc * u = 0
  pins : Function.Surjective (e.pe.repeat C).pin
  cross : QMat.select (e.pe.repeat C).anc *
    (((t.gazer.allWord C).cov 0 ω).mat * u) = (g'.allWord C).B * x

theorem focusing {g' : SiteGeo Ω} (e : g'.Ext t.gazer) (d : Ctx (t.pins C))
    (c : C → Cfg G κ) (ω : C → Ω)
    (hp : Function.Surjective e.pe.pin)
    (hf : ∀ j i, e.pe.anc i ≠ t.fired (c j))
    (hc : ∀ j i, (t.gazer.cov 0 (ω j)).mat (e.pe.anc i) (t.fired (c j)) = g'.B i ()) :
    ∃ u, t.Focus U e d c ω (probe U c) u := by
  classical
  refine ⟨_, glow_probe U d c, ?_, ?_, ?_⟩
  · have hm : QMat.select (e.pe.repeat C).anc * (QMat.select (t.light c)).adj = 0 := by
      apply QMat.ext
      rintro ⟨j,i⟩ k
      rw [QMat.mul_adj_select_apply, QMat.select_apply, ite_eq_right]
      · rfl
      · exact fun h => hf k i (congrArg Prod.snd h)
    rw [← QMat.mul_assoc, hm, QMat.zero_mul]
  · rintro ⟨j,i⟩
    obtain ⟨i,rfl⟩ := hp i
    exact ⟨(j,i), rfl⟩
  · rw [← QMat.mul_assoc, ← QMat.mul_assoc]
    congr 1
    apply QMat.ext
    rintro ⟨j,i⟩ k
    rw [QMat.mul_adj_select_apply, QMat.select_mul_apply, B_apply,
      Geo.cov_allWord, HMat.mat_blockDiag, QMat.blockDiag_apply]
    change (if j = k then (t.gazer.cov 0 (ω j)).mat (e.pe.anc i) (t.fired (c k)) else 0) = _
    split
    · subst k; exact hc j i
    · rfl

public theorem focus (d : Ctx (t.pins C)) (c : C → Cfg G κ) (ω : C → Ω) :
    ∃ u, t.Focus U t.step d c ω (probe U c) u :=
  t.focusing U _ _ _ _ (t.second.pins.comp t.first.pins)
    (fun _ _ => t.fresh _ _) (fun _ _ => t.cross ..)

public theorem bright (d : Ctx (t.pins C)) (x : QCol C) (ω : C → Ω) :
    ∃ u, t.Focus U t.second.step d (allH (G := G) x) ω x u := by
  have hf j : t.fired (allH (G := G) (ι := κ) x j) = t.h :=
    ite_eq_left (isH_allH x j)
  simpa only [probe_allH] using
    t.focusing U t.second.step d (allH (G := G) x) ω t.second.pins
      (fun j i => by rw [hf]; exact t.second.fresh i)
      (fun j i => by rw [hf]; exact t.second.cross _ i)

omit [Fintype C] in
/-- Firings on all-V use intermediate anchors. -/
theorem v_fired (x : QCol C) (j) :
    t.fired (allV (G := G) (ι := κ) x j) = t.v :=
  ite_eq_right (fun h => h)

public theorem vertical (s : Kit) (x : QCol C) :
    ∃ (u : QCol (C × t.first.new.I)) (a : ℝ), 0 ≤ a ∧
      (∀ d : Ctx (t.pins C), probe U (glow d (allV (G := G) x)) =
        (QMat.select (d.restrict (t.second.step.pe.repeat C)).incl.anc).adj * u) ∧
      ∀ ω, s.M ((t.first.new.allWord C).cov 0 ω) u = a := by
  classical
  let f (j : C) := (j, t.first.anchor)
  let u := (QMat.select f).adj * x
  refine ⟨u, s.M (t.first.new.allWord C).X u,
    mul_nonneg (Nat.cast_nonneg _)
      (HMat.quad_nonneg (t.first.new.allWord C).legal.pos.nonneg u), ?_, ?_⟩
  · intro d
    let e := (t.second.step.pe.repeat C).anc
    have hf : (t.light (allV (G := G) (ι := κ) x) : C → _) = e ∘ f := by
      funext j
      exact Prod.ext rfl (t.v_fired _ _)
    change _ = (QMat.select (d.incl.anc ∘ e)).adj * ((QMat.select f).adj * x)
    rw [glow_probe, probe_allV, hf, ← QMat.select_mul f e, ← QMat.select_mul e]
    simp only [QMat.adj_mul, QMat.mul_assoc]
  · intro ω
    have h : ((t.first.new.allWord C).cov 0 ω).push (QMat.select f) =
        (t.first.new.allWord C).X.push (QMat.select f) := by
      have hx : (t.first.new.allWord C).X = HMat.blockDiag (fun _ => t.first.new.X) := rfl
      rw [Geo.cov_allWord, hx]
      refine HMat.ext (QMat.ext fun i j => ?_)
      simp only [HMat.mat_push, HMat.mat_blockDiag, QMat.mul_adj_select_apply,
        QMat.select_mul_apply, QMat.blockDiag_apply, f, t.first.fixed]
    unfold Kit.M u
    rw [← HMat.push_quad, ← HMat.push_quad, h]

end Telescope

namespace Geo.Ext
variable {g' : SiteGeo Ω}

@[expose] public def allWord (e : g.Ext g') (C : Type) [Fintype C] :
    (g.allWord C).Ext (g'.allWord C) :=
  e.word (.refl C)

public theorem allWord_cov_eq (e : g.Ext g') {C : Type} [Fintype C] (ω : C → Ω) :
    ((g'.allWord C).cov 0 ω).select (e.pe.repeat C).anc = (g.allWord C).cov 0 ω :=
  (e.allWord C).cov_eq 0 ω

end Geo.Ext
end OAI.NumberTheory.BSD.RADCOM.C10
