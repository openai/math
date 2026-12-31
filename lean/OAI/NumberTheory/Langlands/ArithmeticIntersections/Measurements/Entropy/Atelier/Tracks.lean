module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Trace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Chain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

/-!
# Tracking a signal through arbitrary recipes

Use label-pair witnesses x,x' on which the signal differs.
If final site y holds it, a distinguishing record is there.
Trace ancestry of such records back through recipes. For vertical
sites this constrains y up to late displacement.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

variable {lens : Unit} [Observer lens]

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Thin Filter
open scoped RealInnerProductSpace ENNReal Topology Classical
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]

namespace Tracks

section
omit [VerticalSystem]

def Near (n : ℕ) (x y : Dial ℕ) :=
  Later n (x-y : Dial ℕ)

variable {x y z : Dial ℕ} {n : ℕ}

lemma Near.mono (h : Near n x y) {m} (k : m ≤ n) : Near m x y :=
  Later.mono h k

lemma Near.of_eq (h : x = y) : Near n x y := by
  rw [Near,h,sub_self]; exact fun _ _ _ => rfl

lemma Near.symm (h : Near n x y) : Near n y x := by
  rw [Near,← neg_sub x]
  exact fun _ _ k => congrArg Neg.neg (h k)

lemma Near.trans (h : Near n x y) (k : Near n y z) : Near n x z := by
  rw [Near, show x - z = (x-y)+(y-z) by abel]
  exact fun _ _ e => congrArg₂ (·+·) (h e) (k e)

lemma near_add (x y z : Dial ℕ) : Near n (x+z) (y+z) ↔ Near n x y := by
  rw [Near,Near,add_sub_add_right_eq_sub]

end

def Detect (F : File V) (ρ : F.A.C → ℕ) (a b : F.L) (x : Dial ℕ) :=
  ∃ r ∈ F.q, Dial.wire ρ r.x = 0 ∧ Dial.wire ρ r.y = x ∧ ¬r.code.rel a b


/-- Recipe chain invariant. Stable under completely arbitrary port switching. -/
def Travel (F G : File V) (f : G.L → F.L) :=
  ∀ τ, G.A.Realizes τ → ∀ n, (∀ i, τ i < n) →
  ∃ ρ, F.A.Realizes ρ ∧ ∃ m ≤ n, (∀ i, ρ i < m) ∧
    ∃ d : Dial ℕ, (∀ σ, ((F.pad ρ σ).pull f).vert (d σ) ≤ G.pad τ σ) ∧
      ∀ a b, ∃ c e, f c = a ∧ f e = b ∧
        ∀ y, Detect G τ c e y → ∃ x, Detect F ρ a b x ∧ Near m (x+d) y

lemma Travel.refl (F : File V) : Travel F F id := by
  intro τ t n k
  exact ⟨τ,t,n,le_rfl,k,0,by simp [pad_pull_id],
    fun a b => ⟨a,b,rfl,rfl,fun y h => ⟨y,h,.of_eq (add_zero _)⟩⟩⟩

variable {F G H : File V}

lemma Travel.trans {f g} (k : Travel F G f) (h : Travel G H g) :
    Travel F H (f ∘ g) := by
  intro τ t n c
  obtain ⟨π,p,i,le,c',d',pad',trace'⟩ := h τ t n c
  obtain ⟨ρ,r,m,mi,q,d,pad,tr⟩ := k π p i c'
  refine ⟨ρ,r,m,mi.trans le,q,d+d',?_,?_⟩
  · intro σ
    refine le_trans ?_ (pad' σ)
    simpa [pad_pull_comp, ← Pad.vert_pull,Pad.vert_vert] using
      Pad.vert_mono (Pad.pull_mono (pad σ) g) (d' σ)

  intro a b
  obtain ⟨s,u,hs,hu,h₁⟩ := tr a b
  obtain ⟨v,w,hv,hw,h₂⟩ := trace' s u
  refine ⟨v,w,(congrArg f hv).trans hs,(congrArg f hw).trans hu, fun y l => ?_⟩
  obtain ⟨z,l',n'⟩ := h₂ y l
  obtain ⟨x,l'',n''⟩ := h₁ z l'
  exact ⟨x,l'',by rw [← add_assoc]; exact ((near_add ..).mpr n'').trans (n'.mono mi)⟩


section
variable {I : Type} [Finite I] {u : I → Bundle V} (s : Step u)
    (i : I) (τ : s.frame.C → ℕ)

/-- Single step: a distinguishing record must be carried from our input
or newly written; in the latter case our input port distinguishes.
Horizontal coordinate zero (after ties) required for the carried case. -/
lemma follow {a b : s.L} (apart : ∀ j, j ≠ i → s.pr j a = s.pr j b)
    {y} (h : Detect s.file τ a b y) :
    (∃ x, Detect (u i).file (τ ∘ s.slot i) (s.pr i a) (s.pr i b) x ∧
      x + Dial.wire τ (s.offset i) = y) ∨
    ((∃ r ∈ s.added, Dial.wire (τ ∘ s.extra) r.x = 0 ∧ Dial.wire (τ ∘ s.extra) r.y = y) ∧
      ¬(u i).port.code.rel (s.pr i a) (s.pr i b)) := by
  obtain ⟨r,m,x,rfl,d⟩ := h
  rcases Multiset.mem_add.mp m with k|k
  · obtain ⟨j,m⟩ := Quiver.mem_finsum.mp k
    obtain ⟨r,l,rfl⟩ := Multiset.mem_map.mp m
    change ¬r.code.rel (s.pr j a) (s.pr j b) at d
    have e : j = i := by
      by_contra ne
      exact d (by rw [apart j ne])
    subst j
    exact .inl ⟨_,⟨r,l,x,rfl,d⟩,rfl⟩

  · obtain ⟨r,l,rfl⟩ := Multiset.mem_map.mp k
    refine .inr ⟨⟨r,l,x,(add_zero _).symm⟩,fun h =>
      d (s.reads r l ((code_iSup_rel ..).mpr fun j => ?_))⟩
    change (u j).port.code.rel (s.pr j a) (s.pr j b)
    by_cases e : j = i
    · subst j; exact h
    rw [apart j e]

omit [Finite I] in
lemma split (x y : (u i).file.L) :
    ∃ a b : s.L, s.pr i a = x ∧ s.pr i b = y ∧ ∀ j, j ≠ i → s.pr j a = s.pr j b := by
  let f z := s.proj.symm (Function.update (Classical.arbitrary _) i z)
  exact ⟨f x,f y,by simp [f,Step.pr],by simp [f,Step.pr],fun j ne => by simp [f,Step.pr,ne]⟩


lemma Travel.recipe : Travel (u i).file s.file (s.pr i) := by
  intro τ t n c
  let ρ := τ ∘ s.slot i
  let g := clear (u i) ρ
  let m := Nat.find g
  refine ⟨ρ,s.realizes_slot t i,m,Nat.find_min' g (fun _ => c _),Nat.find_spec g,
    Dial.wire τ (s.offset i),?_,?_⟩
  · intro σ
    have h := Quiver.board_mono _ _ ((s.pass_le i).trans s.incoming_le) (σ ∘ τ)
    rw [Quiver.board_send] at h
    exact h
  intro a b
  obtain ⟨a,b,rfl,rfl,k⟩ := split s i a b
  refine ⟨a,b,rfl,rfl,?_⟩
  intro y d
  rcases follow s i τ k d with ⟨x,h,e⟩|⟨⟨r,_,_,rfl⟩,ne⟩
  · exact ⟨x,h,.of_eq e⟩
  refine ⟨_,⟨_,(u i).mem,by rw [(u i).axial]; rfl, rfl, ne⟩,?_⟩
  rw [Step.offset,Dial.wire_sub,Dial.wire_comp,Dial.wire_comp, add_sub_cancel]
  intro σ π k
  exact congrArg (s.pos i - r.y) (funext fun j =>
    k _ (Nat.find_min' g (fun _ => s.slot_lt_extra t _ _ j)))

end


/-- Renaming labels, translating vertically and restricting realizations. -/
lemma Travel.rewire [TestAPI] (k : F.A.C → G.A.C)
    (h : ∀ τ, G.A.Realizes τ → F.A.Realizes (τ ∘ k))
    {f} (surj : Function.Surjective f)
    (z) (eq : G.q.patterns = (F.q.send k f z).patterns) :
    Travel F G f := by
  intro τ t n c
  refine ⟨_,h τ t,n,le_rfl,fun _ => c _,Dial.wire τ z,?_,?_⟩
  · intro σ
    rw [File.pad,File.pad,Quiver.board_eq eq,Quiver.board_send]
    exact le_rfl
  intro a b
  obtain ⟨a,rfl⟩ := surj a
  obtain ⟨b,rfl⟩ := surj b
  refine ⟨a,b,rfl,rfl,?_⟩
  rintro _ ⟨r,m,x,rfl,d⟩
  have mem : r.pattern ∈ (F.q.send k f z).patterns := by
    rw [← eq]
    exact Multiset.mem_map.mpr ⟨r,m,rfl⟩
  obtain ⟨s,l,w⟩ := Multiset.mem_map.mp mem
  have spot σ : s.site (σ ∘ τ) = r.site (σ ∘ τ) :=
    congrFun (congrArg Pattern.site w) _
  have ax : Dial.wire τ s.x = 0 := by
    apply DFunLike.ext
    intro σ
    have x0 : r.x (σ ∘ τ) = 0 := DFunLike.congr_fun x σ
    apply s.ap.injective_star
    simpa [Rod.site,Apt.site,x0] using congrArg Prod.fst (spot σ)
  have y : Dial.wire τ s.y = Dial.wire τ r.y :=
    DFunLike.ext _ _ fun σ => congrArg Prod.snd (spot σ)
  have co : s.code = r.code := congrArg Pattern.code w
  rw [← co] at d
  obtain ⟨s,l',rfl⟩ := Multiset.mem_map.mp l
  exact ⟨_,⟨s,l',ax,rfl,d⟩,.of_eq y⟩

/-- Holding, even after realizing sites with ties. -/
def Caught (F : File V) (ρ : F.A.C → ℕ) (y : Dial ℕ) (x : Code F.L) :=
  (F.q.send ρ id 0).Holds y x

lemma caught {y x} (h : F.q.Holds y x) (ρ) : Caught F ρ (Dial.wire ρ y) x := by
  have k := Quiver.Holds.send ρ id 0 h
  rw [add_zero] at k
  exact k


def inspect (F : File V) (ρ : F.A.C → ℕ) (y : Dial ℕ) : Raster V F.L :=
  fun σ => (F.pad ρ σ).vert (-y σ)

lemma Caught.home {ρ y x} (h : Caught F ρ y x) (w : View V) :
    w.Home (inspect F ρ y) x := by
  change w.Free _ (still (axis x 0))
  refine w.free fun σ => ?_
  have le := Pad.vert_mono (Quiver.Holds.axis_le h σ) (-y σ)
  simpa [Quiver.board_send,pad_pull_id,vert_axis,still,inspect,File.pad] using le

lemma Caught.detect {ρ y x} (h : Caught F ρ y x) {a b}
    (d : ¬x.rel a b) : Detect F ρ a b y := by
  unfold Detect
  by_contra! k
  refine d (h a b (fun r m ax e => ?_))
  obtain ⟨r,l,rfl⟩ := Multiset.mem_map.mp m
  rw [Rod.y_send,add_zero] at e
  exact k r l ax e

end Tracks

end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
