module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Green
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Room
public import OAI.NumberTheory.EllipticRank.XTR.FlagTransfer
public import OAI.NumberTheory.EllipticRank.XTR.Cross

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} {κ' : HX.Sig H} {C' : HX H κ'} {D : Lab C'}
variable {p : G.R} {q : H.R}

/-- Pointwise literal transfer presented as relation on cuts. -/
structure Ladder (V : C.Obj) (p : G.R) (W : C'.Obj) (q : H.R) (L : ℝˢ) where
  aligned : p.val ≼ₐ[q.val] 1 ∧ q.val ≼ₐ[p.val] 1
  budget : 0 ≤ L ∧ L ≼ₐ[p.val] 1
  step : V.Sub → W.Sub → Prop
  top : step ⊤ ⊤
  bot : step ⊥ ⊥
  len {a u} : step a u →
    (u.dim / W.dim).val ≤ₐ[p.val] L * (a.dim / V.dim).val
  imp : ∀ {a a' b b' c u u' v v' w}, step a u → step a' u' → step b v → step b' v' →
    step c w → (bad a a' b b' c / V.dim).val ≺ₐ[p.val] 1 →
      (bad u u' v v' w / W.dim).val ≺ₐ[p.val] 1

namespace Ladder
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {W : C'.Obj} {L : ℝˢ} (m : Ladder V p W q L)

def cable (Ω : NSA.Obj.{0}) [HFinite Ω] [Testable Ω] [Nonempty Ω]
    (s : 0 < V.dim) (t : 0 < W.dim) :
    Cable (room Ω s) p (room Ω t) q L where
  aligned := m.aligned
  budget := m.budget
  link a u := ∀ i, m.step (a i) (u i)
  top := fun _ => m.top
  bot := fun _ => m.bot
  len := by
    intro a u x
    unfold Cut.dim
    rw [room_mean,room_mean] <;> try legal
    exact reval_cross _ (by simp only [div_eq_mul_inv]; legal) (by simp only [div_eq_mul_inv]; legal)
      (by rw [HDist.mass_eq]; trop) (by rtrop) (by rtrop [m.aligned]) m.budget.2
      (fun i => m.len (x i))
  go := by
    intro a a' b b' c u u' v v' w x x' y y' z
    rw [go_iff,go_iff]
    unfold stain stat
    rw [room_mean,room_mean] <;> try legal
    intro low
    have k := reval_imp (HDist.measure (HDist.unif Ω))
      (g := fun i => bad (u i) (u' i) (v i) (v' i) (w i) / W.dim)
      (by simp only [div_eq_mul_inv]; legal) (by simp only [div_eq_mul_inv]; legal)
      (by rw [HDist.mass_eq]; trop)
      (by rtrop) (by rtrop [m.aligned])
      (fun _ => div_nonneg (bad_bounds ..).1 s.le) (fun _ => div_nonneg (bad_bounds ..).1 t.le)
      (fun i => by rtrop only [bad_bounds (u i) (u' i) (v i) (v' i) (w i),t])
      (fun i => m.imp (x i) (x' i) (y i) (y' i) (z i))
      (by rtrop only [low])
    rtrop only [m.aligned,k]

theorem pull {s : 0 < V.dim} {t : 0 < W.dim} {X : (room Ω s).Ray} {U : (room Ω t).Ray}
    (x : (m.cable Ω s t).Wire X U) (g : HPerm Ω) :
    (m.cable Ω s t).Wire (X.pull g) (U.pull g) :=
  ⟨x.src.pull g,x.dst.pull g,fun i w => x.cut i (g w)⟩

variable {I : Type} {X : I → V.Flag} {Y : I → W.Flag}

theorem of_transfer {T : Scale}
    (a : p.val ≼ₐ[T.v] 1 ∧ T.v ≼ₐ[p.val] 1)
    (b : q.val ≼ₐ[T.v] 1 ∧ T.v ≼ₐ[q.val] 1)
    (m : 0 ≤ L ∧ T.Mod L) (h : FlagTransfer T L X Y)
    [Nonempty I] :
    ∃ m : Ladder V p W q L, ∀ i t, m.step ((X i).cut t) ((Y i).cut t) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j,x⟩ := (X i).grain
  obtain ⟨k,y⟩ := (Y i).grain
  refine ⟨⟨by trop,by trop,fun x y => ∃ j, lit X j = x ∧ lit Y j = y,?_,?_,?_,?_⟩,
    fun j t => ⟨(j,t),rfl,rfl⟩⟩
  · exact ⟨(i,min j.lo k.lo),x.low (min_le_left ..),y.low (min_le_right ..)⟩
  · let t := max j.hi k.hi + 1
    exact ⟨(i,t),x.high (show j.hi < t by unfold t; trop),y.high (show k.hi < t by unfold t; trop)⟩
  · rintro _ _ ⟨z,rfl,rfl⟩
    have h := h.len z; unfold litLen at h; trop
  · rintro _ _ _ _ _ _ _ _ _ _ ⟨d,rfl,rfl⟩ ⟨e,rfl,rfl⟩ ⟨f,rfl,rfl⟩ ⟨g,rfl,rfl⟩ ⟨r,rfl,rfl⟩ s
    have h := h.good d e f g r (by unfold litBad; trop)
    unfold litBad at h; trop

end Ladder
end OAI.NumberTheory.RankCircuits.XTR.Lab
