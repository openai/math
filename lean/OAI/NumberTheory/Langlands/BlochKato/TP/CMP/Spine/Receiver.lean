module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clear
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Kiosk

/-!
# Reception inside a root-place sector

A sector reading has kernel expressed by a local depth condition.
At a vertex and at the critical mass this reads nominal values.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Spine
open Clear

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}

abbrev fieldSlot (S : Stage K) (M) (X : Test) := (S.F M).slot (X.cut K) 0

abbrev zone (S : Stage K) (M) (X : Test) (p) :=
  (S.F M).cut (X.cut K) (tack K X.root p) 0

abbrev wire (S : Stage K) (M) (X : Test) (p) :=
  (S.F M).slot (insert (tack K X.root p) (X.cut K)) 0

variable {v : VPlace} {U : Set PinPoint} {p : Pin} {t : ℝ}

abbrev Line (t : ℝ) (x : fieldSlot S M X) (y : (J.curve M X).L v) :=
  (J.port M X).raft.Matches (J.fil M X) (J.stamp M X) v t (((J.port M X).emb 0).f x) y

lemma line_note (M : Coef) (X : Test) (v t w) :
    J.Line (X:=X) (M:=M) t (source S M (X.cut K) w).val (J.note M X v w) := by
  have e : J.stamp M X (J.nom M X w) =
      ((J.port M X).emb 0).f (source S M (X.cut K) w).val := J.opens M X w
  rw [Line, ← e]
  exact Raft.matches_self _

lemma line_exists (t) {y} (l : y ∈ J.lit M X v) :
    ∃ x, (fieldSlot S M X).p 0 x = x ∧ J.Line t x y := by
  suffices ∀ a, a = -drip K X.root 0 →
      ∃ x, ((S.F M).slot (X.cut K) a).p 0 x = x ∧
        (J.port M X).raft.Matches (J.fil M X) (J.stamp M X) v t (((J.port M X).emb a).f x) y
    from this _ (by simp)
  rintro _ rfl
  exact (J.on M X).approximate (d:=0) (v:=v) ⟨y,l⟩ t

variable (c : Checkers v U p) (n : 0 ≤ t)
include c n

lemma wire_zero (x : fieldSlot S M X) :
    (zone S M X (t • p)).f x = 0 ↔
      ((J.port M X).emb 0).f x ∈ (J.port M X).bight v U t := by
  have h := (J.tight M X).cut_bight c 0 t n
  rw [show -drip K X.root 0 = 0 by simp] at h
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add] at h
  exact h x

lemma bay_line {x y} (m : J.Line (M:=M) (X:=X) t x y) :
    y ∈ J.bay M X v U t ↔ (zone S M X (t • p)).f x = 0 :=
  (Port.bay_iff (J.on ..) m).trans (J.wire_zero c n x).symm

lemma receiver (M X) :
    ∃ r : J.lit M X v →ₗ[S.E.R] (wire S M X (t • p)).cycles 0,
      ∀ y x, J.Line t x y.val → (r y).val = (zone S M X (t • p)).f x := by
  let T := wire S M X (t • p)
  let f := zone S M X (t • p)
  choose w h m using fun y : J.lit M X v => J.line_exists t y.prop
  have cy y : f.f (w y) ∈ T.cycles 0 := by
    refine ⟨f.homog (h y), ?_⟩
    change (wire S M X _).d _ = _
    rw [f.d_f]
    apply (J.wire_zero c n _).mpr
    rw [← DC.Hom.d_f]
    exact (J.port M X).line_bight ((J.on M X).d_mem (m y))
  have law y x (e : J.Line t x y.val) : f.f (w y) = f.f x := by
    rw [← sub_eq_zero, ← map_sub]
    apply (J.bay_line c n (x:=w y - x) (by rw [Line,map_sub]; exact (m y).sub e)).mp
    simp
  refine ⟨⟨⟨fun y => ⟨_,cy y⟩, ?_⟩, ?_⟩,law⟩
  · intro y z
    refine Subtype.ext ((law _ (w y + w z) ?_).trans (map_add f.f _ _))
    rw [Line,map_add]; exact (m y).add (m z)
  · intro a y
    refine Subtype.ext ((law _ (a • w y) ?_).trans (map_smul f.f _ _))
    rw [Line,map_smul]; exact (m y).smul a

def listen (M X) := (J.receiver c n M X).choose

lemma hears_line (y : J.lit M X v) {x} (m : J.Line t x y.val) :
    (J.listen c n M X y).val = (zone S M X (t • p)).f x :=
  (J.receiver c n M X).choose_spec y x m

lemma listen_zero (y : J.lit M X v) :
    J.listen c n M X y = 0 ↔ y.val ∈ J.bay M X v U t := by
  obtain ⟨_,_,m⟩ := J.line_exists t y.prop
  rw [J.bay_line c n m, ← J.hears_line c n y m]
  exact Subtype.ext_iff

lemma fidelity (h : S.Primed) (nil : X.cut K = ∅) (wide : t * Pin.width p = S.b X.root)
    {y} (l : y ∈ J.lit M X v) :
    ∃! w, y - J.note M X v w ∈ J.bay M X v U t := by
  have eq : Pin.width (t • p) = S.b X.root := by rwa [map_smul,smul_eq_mul]
  have b := (critical h M _ (smul_nonneg n c.nonneg) eq nil).comp (source_bij S M nil)
  obtain ⟨w,e⟩ := b.2 (J.listen c n M X ⟨y,l⟩)
  have iff (x) :
      y - J.note M X v x ∈ J.bay M X v U t ↔
      ((zone S M X (t • p)).cycles 0 ∘ source S M (X.cut K)) x = J.listen c n M X ⟨y,l⟩ := by
    let a : J.lit M X v := ⟨_,J.lit_note M X v x⟩
    have k : J.listen c n M X a =
        ((zone S M X _).cycles 0 ∘ source S M _) x :=
      Subtype.ext (J.hears_line c n a (J.line_note ..))
    rw [← k,eq_comm,← sub_eq_zero, ← map_sub,J.listen_zero]
    rfl
  exact ⟨w,(iff w).mpr e,fun x d => b.1 (((iff x).mp d).trans e.symm)⟩

omit n

/-- Critical duration. -/
lemma tune (h : S.Primed) (nil : X.cut K = ∅) (m : 0 < Pin.width p)
    {y} (l : y ∈ J.lit M X v) :
    ∃! w, y - J.note M X v w ∈ J.bay M X v U (S.b X.root / Pin.width p) :=
  J.fidelity c (div_nonneg (h.pos _).le m.le) h nil (div_mul_cancel₀ _ m.ne') l

omit c

lemma onAir (h : S.Primed) : J.OnAir := by
  intro M r v g x y a
  have a' : J.note M (Fan.vertex r).test v x - J.note M (Fan.vertex r).test v y ∈ J.shade M _ v g := a
  obtain ⟨T,q,_,U,⟨p,c⟩,m,d⟩ := a' (by rw [Fan.test_labels]; trivial)
  rw [map_sub,J.thinner_note,J.thinner_note] at d
  have pos : 0 < Pin.width p := Pin.width_pos (lt_of_le_of_ne' c.nonneg (by
    intro e
    have u := c (g (Fan.vertex r).test.root • basePt v)
    simp [e,m] at u))
  have nil : T.cut K = ∅ := by simp [Test.cut,q.fan,Fan.test,Fan.vertex,Fan.leaves]
  exact (J.tune c h nil pos (J.lit_note M T v x)).unique
    (by rw [sub_self]; exact Submodule.zero_mem _) (J.bay_dark _ _ _ _ _ d)

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
