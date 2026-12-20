module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Shoal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

abbrev Pool (V : C.Obj) (I : NSA.Obj.{0}) [Testable I] [Nonempty I] (m : G.R) :=
  Shoal V I m × OrderDual (Shoal V I m)

variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I]
open Shoal

/-- Track the upper part (score ≥ t) and dually the lower part (score < -t).
Incidence lives in Pool, a modular lattice also satisfying a Fano
inequality given `Two`. -/
def mark (m : G.R) (X : I → V.Flag) (t : ℝˢ) (lx : Legal X := by legal) : Pool V I m :=
  (emit m (fun i => (X i).cut t), OrderDual.toDual (emit m (fun i => (X i).cut (-t))))

variable {X Y : I → V.Flag} {m : G.R} {t s : ℝˢ} {lx : Legal X} {ly : Legal Y}

theorem mark_antitone (h : s ≤ t) : mark m X t lx ≤ mark m X s lx := by
  constructor
  · exact emit_mono (fun i => (X i).antitone h)
  · exact emit_mono (fun i => (X i).antitone (neg_le_neg h))

theorem mark_le :
    mark m X t lx ≤ mark m Y s ly ↔
    Small pebble m (ravg fun i => ((X i).cut t).leak ((Y i).cut s)) ∧
    Small pebble m (ravg fun i => ((Y i).cut (-s)).leak ((X i).cut (-t))) := Iff.rfl

theorem mark_disjoint :
    mark m X t lx ⊓ mark m Y s ly ≤ ⊥ ↔
    Small pebble m (ravg fun i => ((X i).cut t ⊓ (Y i).cut s).leak ⊥) ∧
    Small pebble m (ravg fun i => (⊤ : V.Sub).leak ((X i).cut (-t) ⊔ (Y i).cut (-s))) := Iff.rfl

theorem mark_bot :
    mark m X t lx ≤ ⊥ ↔
    Small pebble m (ravg fun i => ((X i).cut t).leak ⊥) ∧
    Small pebble m (ravg fun i => (⊤ : V.Sub).leak ((X i).cut (-t))) := Iff.rfl

theorem leak_low {T : Scale} {v : G.R} (sv : Small T m v)
    {a b : I → V.Sub} (h : (ravg fun i => (a i).leak (b i)) ≤ v)
    (la : Legal a := by legal) (lb : Legal b := by legal) :
    Small T m (ravg fun i => (a i).leak (b i)) := by
  have n : 0 ≤ ravg fun i => (a i).leak (b i) := by
    focus_sum; intro; exact Sub.leak_nonneg ..
  rtrop only [sv,h,n]

def strip : ℝˢ := 1/1000

theorem mark_near (h : s + strip ≤ t) (d : Small pebble m (d2 X Y)) :
    mark m X t lx ≤ mark m Y s ly := by
  have v : Small pebble m (1000000*d2 X Y) := by rtrop only [d]
  unfold strip at h
  rw [mark_le]
  constructor <;> refine leak_low v ?_ <;> unfold d2 <;> focus_sum <;> intro i <;>
    unfold e <;> stage (X i) (Y i) <;> intros <;> split_ifs <;> cash

theorem mark_join (h : 2*s ≤ t) :
    mark m (fun i => X i + Y i) t ≤ mark m X s lx ⊔ mark m Y s ly := by
  have a : ∀ i, (X i + Y i).cut t ≤ (X i).cut s ⊔ (Y i).cut s := by
    intro i; stage (X i) (Y i); intros; grind
  have b : ∀ i, (X i).cut (-s) ⊓ (Y i).cut (-s) ≤ (X i + Y i).cut (-t) := by
    intro i; stage (X i) (Y i); intros; cash
  constructor
  · exact emit_mono a
  · exact emit_mono b

theorem mark_absorb (h : s + strip ≤ t) (n : strip ≤ t)
    (k : mark m X strip lx ≤ mark m Y (-strip) ly) :
    mark m X t lx ≤ mark m (fun i => X i + Y i) s := by
  obtain ⟨a,b⟩ := mark_le.mp k
  rw [mark_le]
  refine ⟨leak_low a ?_,leak_low b ?_⟩
  all_goals focus_sum; intro i; stage (X i) (Y i); intros; split_ifs <;> grind

theorem mark_light (h : s + strip ≤ t)
    (k : ∀ i, (Y i).Within (-strip) strip) (ly : Legal Y) :
    mark m X t lx ≤ mark m (fun i => X i + Y i) s ∧
    mark m (fun i => X i + Y i) t ≤ mark m X s lx := by
  constructor <;> constructor <;> apply emit_mono <;> intro i <;>
    stage (X i) (Y i) [k i] <;> intros <;> cash
