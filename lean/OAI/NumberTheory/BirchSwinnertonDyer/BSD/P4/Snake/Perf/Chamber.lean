module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Stroke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BoardAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WBoard

/-!
# Reading strike comparisons on two-edge slots

Triangle and disjoint-square comparisons can be made on a lit two-edge
forest, covered by the requested restriction. The keys for all the runs
fit one common board (possibly reversing an edge). Thus on this slot we
can use the sensor matrix profile to detect equality.

No use of a solved full wire relation on one board as an input on another;
each law checked anew in a single test chamber.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}

set_option maxHeartbeats 30000
namespace Perf

open LegTwist

variable (X : Perf C T v u) (o : Voice)
variable {f g : Edge ℝ} {F G : List (Edge ℝ)} {z : ℝ}

abbrev ray (e : Edge ℝ) (k : J) : Cut Seam :=
  ⟨(X.spoke e k).seam,(X.spoke e k).seam_nonneg⟩

lemma ray_small (e k) : (X.ray e k).val.Compact := (X.spoke e k).compact

lemma ray_thick (e k a b) :
    (X.ray e k).val.thick a b = (X.place k).len * (T.clock e).seam.thick a b := by
  simp only [(X.zoom e k).seam,Seam.toProfile_smul,Profile.thick_smul]

lemma ray_rev_thick (e k a b) :
    (revCut (X.ray e k)).val.thick a b =
      (X.place k).len * (T.clock e).seam.thick b a := by
  rw [← ray_thick]
  exact Profile.thick_transpose ..

private lemma ray_increase {a b c r : ℝ} (hr : 0 < r)
    (h : 0 < a → 0 < b → 3 * (a+b) ≤ c) :
    0 < r*a → 0 < r*b → r*a + r*b ≤ r*c := by
  rw [mul_pos_iff_of_pos_left hr,mul_pos_iff_of_pos_left hr, ← mul_add,
    mul_le_mul_iff_right₀ hr]
  intro ha hb
  linarith [h ha hb]

lemma ray_horn (h : T.Horn x y z) (k) :
    Triangles.triangle (revCut (X.ray (x,z) k)).val (revCut (X.ray (y,z) k)).val
      (X.ray (x,y) k).val := by
  intro c a b
  rw [ray_rev_thick,ray_rev_thick,ray_thick]
  exact ray_increase (X.place k).len_pos (Theme.horn_clock h a b c)

lemma ray_span (h : T.Span x y z) (k) :
    Triangles.triangle (revCut (X.ray (x,y) k)).val (X.ray (y,z) k).val
      (X.ray (x,z) k).val := by
  intro b a c
  rw [ray_rev_thick,ray_thick,ray_thick]
  exact ray_increase (X.place k).len_pos (Theme.span_clock h a b c)

abbrev probeCuts (r : (X.W o).Probe) (G) :=
  r.cuts (X.W o).dial (X.cuts (o.axes T) G)

lemma probe_one (r) (l : Live (o.axes T) e) :
    X.probeCuts o r [e] = [edgeCut l.src l.dst (X.ray e r.i)] := by
  erw [probeCuts, ← X.gate_cuts l, Sonde.cuts_gate]
  rfl

lemma probe_cons (r) (l : Live (o.axes T) e) (F) :
    X.probeCuts o r (e::F) = edgeCut l.src l.dst (X.ray e r.i) :: X.probeCuts o r F := by
  change X.probeCuts o r [e] ++ X.probeCuts o r F = _
  rw [probe_one _ _ _ l]; rfl

/-- A test chamber on the given list. -/
structure Chamber (F : List (Edge ℝ)) where
  lit : Lit (o.axes T) F
  forest : Forest F
  board (r : (X.W o).Probe) : WBoard (X.W o).I
  wf (r) : (board r).WFAt r.p
  scuts (r) : (board r).scuts r.p = X.probeCuts o r F

namespace Chamber
variable {X o} (H : X.Chamber o F)
variable {σ τ υ : State T (o.axes T)}

lemma accurate (r : (X.W o).Probe) :
    r.sense.Accurate (H.board r).Fits (X.probeCuts o r F) (H.board r).Labels :=
  r.sense.accurate_board (H.wf r) (by rw [H.scuts]; simp)

structure Hears (l : Live (o.axes T) e) : Prop where
  covers : T.scene.Covers F [e]
  fits (r) : (H.board r).Fits ((X.gate l).key r.i)

lemma restr {l : Live (o.axes T) e} (h : H.Hears l) :
    (X.W o).station.Restr (X.cuts (o.axes T) [e]) (X.cuts (o.axes T) F) := by
  intro r
  have t := r.sense.listens_board (H.wf r) (ps := X.probeCuts o r F) (by rw [H.scuts]; simp) (h.fits r)
  change r.sense.Listens _ (.edge l.src l.dst (X.ray _ r.i)) at t
  change r.sense.Restr (X.probeCuts o r [e]) _
  rw [probe_one _ _ _ l]
  simpa [Sense.listens_edge] using t

abbrev printMat (r : (X.W o).Probe) (σ τ : State T (o.axes T)) (g) :=
  (X.coeff.profile r.p g σ τ).map (PadicInt.toZModPow r.n)

variable {d d' : (X.W o).T}
variable {a b : Sat (X.stave o σ F) (X.stave o τ F) d}
variable {c : Sat (X.stave o τ F) (X.stave o υ F) d'}

def Prints (a : Sat (X.stave o σ F) (X.stave o τ F) d) : Prop :=
  ∀ r, (X.W o).station.Shows r (H.board r).Fits a (printMat r σ τ)

include H in
lemma solid (σ) : (X.W o).station.Slot (X.cuts (o.axes T) F) (X.word σ) :=
  X.solid o (X.valid_word o σ) H.forest

lemma prints (r : Run e σ τ) (h : H.Hears r.live) :
    H.Prints (X.strikeOn o r h.covers) := by
  intro s
  have t := X.stroke_rod_impl o r
  have u := t.has.shows s (K := (H.board s).Fits) fun _ k => by
    rcases t.works.single _ _ k with rfl | rfl | rfl
    · exact .glob
    · exact h.fits s
    · exact (h.fits s).rev
  have eq : (X.rod o r s.i).testMat s.p s.n = printMat s σ τ := by
    funext g
    rw [WOp.testMat, t.mat]
  rw [eq] at u
  exact u.descend (H.solid σ) (H.solid τ) (H.restr h)

namespace Prints
variable {H}

lemma relax (h : H.Prints a) (l : d ≤ d') : H.Prints (a.relax l) :=
  fun r => (h r).relax l

lemma unique (h : H.Prints a) (k : H.Prints b) : a = b :=
  Station.ext_shows (H.solid _) (H.solid _) fun r =>
    (h r).compared (k r) (H.accurate r) (fun _ _ => rfl)

lemma comp (h : H.Prints a) (k : H.Prints c)
    (p : Bend σ.arity τ.arity υ.arity) : H.Prints (a.comp c) := by
  intro r
  have eq : printMat r σ υ = fun g => printMat r τ υ g * printMat r σ τ g := by
    funext g
    rw [printMat,← X.coeff.profile_mul _ _ _ _ _ p,Matrix.map_mul]
  rw [eq]
  exact (h r).comp (k r)

end Prints
end Chamber

lemma wf_pair {I : Type} {a b c d : I} {e f : Cut Seam} {p : Nat.Primes}
    (ac : a ≠ c) (ba : b ≠ a) (bc : b ≠ c) (da : d ≠ a) (dc : d ≠ c)
    (he : e.val.Compact) (hf : f.val.Compact) :
    (⟨[],[(a,b,e),(c,d,f)]⟩ : WBoard I).WFAt p := by
  constructor
  · simp
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    rintro _ _ _ (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> assumption
  · simpa using ac
  · refine .star ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    rintro _ _ _ (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · simp [ba,bc]
    · simp [da,dc]

section Duo
variable (l : Live (o.axes T) e) (m : Live (o.axes T) f)
variable (tt : e.1 ≠ f.1) (ht : e.2 ≠ f.1) (th : f.2 ≠ e.1)

def duo : X.Chamber o [e,f] where
  lit := by simp [l,m]
  forest := by simp [Forest,tt]
  board r := ⟨[],[(l.src,l.dst,X.ray e r.i), (m.src,m.dst,X.ray f r.i)]⟩
  wf r := by
    have a : l.src ≠ m.src := fun h => tt (congrArg Subtype.val h)
    have b : l.dst ≠ m.src := fun h => ht (congrArg Subtype.val h)
    have c : m.dst ≠ l.src := fun h => th (congrArg Subtype.val h)
    exact wf_pair a l.lt'.ne' b c m.lt'.ne' (X.ray_small ..) (X.ray_small ..)
  scuts r := by rw [probe_cons _ _ _ l,probe_one _ _ _ m]; rfl

lemma duo_left : (X.duo o l m tt ht th).Hears l :=
  ⟨.head, fun _ => WBoard.Fits.spoke (List.mem_cons_self ..) le_rfl⟩

lemma duo_right : (X.duo o l m tt ht th).Hears m :=
  ⟨.tail, fun _ => WBoard.Fits.spoke (List.mem_cons_of_mem _ (List.mem_cons_self ..)) le_rfl⟩

end Duo

lemma hears_skew (l : Live (o.axes T) e) (m : Live (o.axes T) f) (p : Skew e f) :
    ∃ H : X.Chamber o [e,f], H.Hears l ∧ H.Hears m :=
  ⟨X.duo o l m p.tt p.ht p.th.symm, X.duo_left .., X.duo_right ..⟩

variable (l : Live (o.axes T) (x,y)) (m : Live (o.axes T) (y,z)) (n : Live (o.axes T) (x,z))

lemma hears_horn (h : T.scene.guard (x,z) (y,z) (x,y)) :
    ∃ H : X.Chamber o [(x,z),(y,z)], H.Hears l ∧ H.Hears m ∧ H.Hears n := by
  have g : T.Horn x y z := by
    cases h
    · assumption
    · exact (m.lt.ne rfl).elim
  refine ⟨X.duo o n m l.lt.ne m.lt.ne' n.lt.ne', ⟨.guard h .head .tail, fun r => ?_⟩,
    X.duo_right .., X.duo_left ..⟩
  exact WBoard.Fits.triangle (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) l.lt'.ne
    (X.ray_small ..) (X.ray_horn g _)

/-- In a span, the board reverses the second edge. -/
def duoSpan : X.Chamber o [(x,y),(y,z)] where
  lit := by simp [l,m]
  forest := by simp [Forest,show x ≠ y from l.lt.ne]
  board r := ⟨[],[(l.src,l.dst,X.ray (x,y) r.i), (m.dst,m.src,revCut (X.ray (y,z) r.i))]⟩
  wf _ := wf_pair n.lt'.ne l.lt'.ne' m.lt'.ne l.lt'.ne' m.lt'.ne
    (X.ray_small ..) ((X.ray_small ..).transpose)
  scuts r := by
    rw [probe_cons _ _ _ l,probe_one _ _ _ m,← edgeCut_rev m.dst m.src]
    rfl

lemma hears_span (h : T.scene.guard (x,y) (y,z) (x,z)) :
    ∃ H : X.Chamber o [(x,y),(y,z)], H.Hears l ∧ H.Hears m ∧ H.Hears n := by
  have g : T.Span x y z := by
    cases h
    · exact (m.lt.ne rfl).elim
    · assumption
  refine ⟨X.duoSpan o l m n, ⟨.head, fun r => ?_⟩, ⟨.tail, fun r => ?_⟩,
    ⟨.guard h .head .tail, fun r => ?_⟩⟩
  · exact WBoard.Fits.spoke (List.mem_cons_self ..) le_rfl
  · rw [← WBoard.fits_rev]
    exact WBoard.Fits.spoke (List.mem_cons_of_mem _ (List.mem_cons_self ..)) le_rfl
  · exact WBoard.Fits.triangle (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) n.lt'.ne
      (X.ray_small ..) (by rw [revCut_revCut]; exact X.ray_span g _)

lemma hears_turn (t : T.Turn e f g)
    (l : Live (o.axes T) e) (m : Live (o.axes T) f) (n : Live (o.axes T) g)
    (he : T.scene.Covers F [e]) (hf : T.scene.Covers F [f]) (hg : T.scene.Covers F [g]) :
    ∃ G, T.scene.Covers F G ∧ ∃ H : X.Chamber o G, H.Hears l ∧ H.Hears m ∧ H.Hears n := by
  cases t with
  | horn h => exact ⟨_,hg.cons hf,X.hears_horn o l m n h⟩
  | horn' h =>
    obtain ⟨_,a,b,c⟩ := X.hears_horn o m l n h
    exact ⟨_,hg.cons he,_,b,a,c⟩
  | span h => exact ⟨_,he.cons hf,X.hears_span o l m n h⟩
  | span' h =>
    obtain ⟨_,a,b,c⟩ := X.hears_span o m l n h
    exact ⟨_,hf.cons he,_,b,a,c⟩

end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
