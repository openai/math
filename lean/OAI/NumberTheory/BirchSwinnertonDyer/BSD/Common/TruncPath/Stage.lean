module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Gauge.Patch

/-!
# Paths along the scene

Choose a family of paths for each scene (independently of sector).
The effect of moves of the scene is given by prefixing loops.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.TruncPath
open scoped Analytic
open BSD.P4.Interp Propagation

section Arc
open Path.Homotopic.Quotient

variable {D X : Type} [TopologicalSpace D] [TopologicalSpace X] {a b c : X}

lemma cast_trans {a' b' c'} (ha : a' = a) (hb : b' = b) (hc : c' = c)
    (p : Arc a b) (q : Arc b c) :
    (p.cast ha hb).trans (q.cast hb hc) = (p.trans q).cast ha hc := by subst_vars; simp

lemma cast_end_twice {b₁ b₂} (h : b₁ = b) (k : b₂ = b₁) (p : Arc a b) :
    (p.cast rfl h).cast rfl k = p.cast rfl (k.trans h) := by subst_vars; simp

lemma cast_smul {b'} (h : b' = b) (g : Loop a) (p : Arc a b) :
    (g • p).cast rfl h = g • p.cast rfl h := by subst b'; simp

lemma smul_trans (g : Loop a) (p : Arc a b) (q : Arc b c) :
    (g • p).trans q = g • (p.trans q) := trans_assoc ..

lemma exists_smul (p q : Arc a b) : ∃ g : Loop a, g • p = q :=
  ⟨Loop.arc.symm (q.trans p.symm), by simp [smul_def]⟩

lemma smul_inj (p : Arc a b) {g h : Loop a} (e : g • p = h • p) : g = h :=
  Loop.arc.injective (by simpa [smul_def] using congrArg (·.trans p.symm) e)

def Continues (m : C(D,X)) (r : ∀ z, Arc a (m z)) : Prop :=
  ∀ z w (p : Arc z w), (r z).trans (p.map m) = r w


lemma exists_continues [SimplyConnectedSpace D] [PathConnectedSpace X] (a : X) (m : C(D,X)) :
    ∃ r : ∀ z, Arc a (m z), Continues m r := by
  let z₀ := Classical.ofNonempty (α:=D)
  let q : Arc a (m z₀) := .mk (PathConnectedSpace.somePath ..)
  let s (z) : Arc z₀ z := .mk (PathConnectedSpace.somePath ..)
  refine ⟨fun z => q.trans ((s z).map m), fun z w p => ?_⟩
  rw [trans_assoc,← map_trans, Subsingleton.elim ((s z).trans p) (s w)]

lemma Continues.loop [PathConnectedSpace D] {m : C(D,X)} {r : ∀ z, Arc a (m z)}
    (h : Continues m r) (u : C(D,D)) (e : ∀ z, m (u z) = m z) :
    ∃ g : Loop a, ∀ z, r (u z) = (g • r z).cast rfl (e z) := by
  let z₀ := Classical.ofNonempty (α:=D)
  obtain ⟨g,k⟩ := exists_smul ((r z₀).cast rfl (e z₀)) (r (u z₀))
  refine ⟨g,fun z => ?_⟩
  let p : Arc z₀ z := .mk (PathConnectedSpace.somePath ..)
  have hp : (p.map u).map m = (p.map m).cast (e z₀) (e z) := by
    have eq := send_comp (f:=u) (g:=m) (ha:=rfl) (hb:=rfl) (ha':=rfl) (hb':=rfl)
      (ha'':=(e z₀).symm) (hb'':=(e z).symm) e p
    rw [send_rfl,send_rfl] at eq; exact eq
  rw [← h _ _ (p.map u),← k,hp,← cast_smul,cast_trans,smul_trans,h]

end Arc

namespace Slice
variable {X : Sch ℚ} [X.IsAffineCurve] {d : ℕ} {a b : X.pts ℚ} {e f : Emb}
  (S : Slice X d a b)
variable {C : Scene S.B.T}

lemma has_root (C : Scene S.B.T) : ∃ r : ∀ z, Arc (cx X a) (S.mark C z),
    Continues (S.mark C) r := by
  have := curve_pathConnected X incQ
  exact exists_continues ..

def root := (S.has_root C).choose

lemma root_cont : Continues (S.mark C) S.root := (S.has_root C).choose_spec

def pose (g : Loop (cx X a)) (z : C.D) : Arc (cx X a) (S.mark C z) := g • S.root z

lemma pose_cont (g : Loop (cx X a)) : Continues (S.mark C) (S.pose g) :=
  fun z w p => by unfold pose; rw [smul_trans,S.root_cont]


lemma move_exists (u : C.moves) :
    ∃ g : Loop (cx X a), ∀ z, S.root (C.act [u] z) = (g • S.root z).cast rfl (S.mark_act [u] z) :=
  S.root_cont.loop ⟨_,C.continuous_act [u]⟩ (S.mark_act [u])

def spin (u : C.moves) := (S.move_exists u).choose

def turn (l : C.Word) := (l.map S.spin).prod

lemma pose_one_move (x : Loop (cx X a)) (u : C.moves) (z : C.D) :
    S.pose x (C.act [u] z) =
      (S.pose (x * S.spin u) z).cast rfl (S.mark_act [u] z) := by
  unfold pose; rw [(S.move_exists u).choose_spec, ← cast_smul,← mul_smul]; rfl

lemma pose_act (x : Loop (cx X a)) (l : C.Word) (z : C.D) :
    S.pose x (C.act l z) =
      (S.pose (x * S.turn l) z).cast rfl (S.mark_act l z) := by
  induction l generalizing x with
  | nil =>
    change _ = (S.pose (x * 1) z).cast rfl rfl
    simp
  | cons u l ih =>
    have t : S.turn (u::l) = S.spin u * S.turn l := by simp [turn]
    exact (S.pose_one_move x u (C.act l z)).trans (by rw [ih,cast_end_twice,t,mul_assoc])


lemma turn_bound (L : Gauge (Loop (cx X a))) (C : Scene S.B.T) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ l : C.Word, L.size (S.turn l) ≤ b * l.length := by
  obtain ⟨m,hm⟩ := (Set.finite_range (fun u : C.moves => L.len (S.spin u))).bddAbove
  suffices ∀ l : C.Word, L.len (S.turn l) ≤ m * l.length from
    ⟨m,by positivity,fun l => by exact_mod_cast this l⟩
  intro l
  induction l with
  | nil => simp [turn,L.one]
  | cons u l ih =>
    rw [List.length_cons,mul_add,mul_one,add_comm,
      show S.turn (u::l) = S.spin u * S.turn l by simp [turn]]
    exact (L.mul ..).trans (add_le_add (hm (Set.mem_range_self u)) ih)

abbrev Tag (_S : Slice X d a b) (n : ℕ+) := Image (ZMod n) d (cx X a) (cx X a)

abbrev tagger (n : ℕ+) : Loop (cx X a) →* S.Tag n := Image.loop

variable {n : ℕ+} {U V : DivTable S.B.T}

lemma pos_exists (i : U.Index n) (z : C.D)
    (hz : S.Ends e U i.base (S.mark C z)) :
    ∃ t : S.Tag n, ∀ x, S.Valid e i (S.pose x z) ↔ S.tagger n x = t := by
  obtain ⟨q,hq⟩ := S.exists_valid i hz
  obtain ⟨x,rfl⟩ := exists_smul (S.root z) q
  refine ⟨S.tagger n x,fun y => ?_⟩
  rw [S.valid_iff_img i hq, pose, smul_def, smul_def, Image.img_trans, Image.img_trans]
  exact (Image.trans_inj_left _).eq_iff

/-- Group position of high point at the mark. -/
def pos (e : Emb) (M : C.Mark U) (i : U.Index n) : S.Tag n :=
  Classical.epsilon fun t =>
    ∀ x, S.Valid e i (S.pose x (M.d i.base 0)) ↔ S.tagger n x = t

variable {S} {A : C.Access e}

lemma at_pos (h : S.Agree A) {M : C.Mark U} (v : A.Visits M) (i : U.Index n) (x) :
    S.Valid e i (S.pose x (M.d i.base 0)) ↔ S.tagger n x = S.pos e M i :=
  Classical.epsilon_spec (S.pos_exists i _ (h.center v i.base)) x

lemma pos_next (h : S.Agree A) {M : C.Mark U} {N : C.Mark V}
    (v : A.Visits M) (v' : A.Visits N)
    (W : S.Lift A n) (l : C.Word)
    {i : U.Index n} {j : V.Index n}
    (hi : W.Hits i (M.d i.base 0))
    (hj : W.Hits j (C.act l (N.d j.base 0))) :
    S.pos e N j = S.pos e M i * S.tagger n (S.turn l) := by
  obtain ⟨x,hx⟩ := (Image.loop_surj : Function.Surjective (S.tagger n)) (S.pos e M i)
  rw [← hx,← map_mul,eq_comm, ← at_pos h v']
  have t := W.valid_next h hi hj ((at_pos h v i x).mpr hx) (.mk (PathConnectedSpace.somePath ..))
  rw [S.pose_cont, S.pose_act] at t
  simpa [cast_end_twice] using S.valid_cast (S.mark_act ..).symm t

variable (S) (L : Gauge (Loop (cx X a)))

abbrev tagSize (n : ℕ+) : Gauge (S.Tag n) := L.map Image.loop_surj

def deck : S.Tag n → Loop (cx X a) := L.rep Image.loop_surj

@[simp] lemma tag_deck (t : S.Tag n) : S.tagger n (S.deck L t) = t :=
  L.apply_rep _ _

/-- Short loop from patch tag to a group position. -/
def short (f : S.Tag n → S.Tag n) (u : S.Tag n) : Loop (cx X a) :=
  S.deck L ((f u)⁻¹ * u)

@[simp]
lemma tag_short (f) (u : S.Tag n) : S.tagger n (S.short L f u) = (f u)⁻¹ * u :=
  S.tag_deck ..

lemma short_size (f) (u : S.Tag n) :
    L.size (S.short L f u) = (S.tagSize L n).dist u (f u) := by
  rw [Gauge.dist_comm, Gauge.dist, Gauge.size, short, deck, L.len_rep]

lemma deck_size (t : S.Tag n) :
    L.size (S.deck L t) ≤ Nat.card (S.Tag n) := by
  rw [Gauge.size,deck,L.len_rep,Nat.cast_le]
  exact ((S.tagSize L n).len_card _).le


variable {S}

lemma valid_long (h : S.Agree A) {M : C.Mark U} (v : A.Visits M)
    (i : U.Index n) (f : S.Tag n → S.Tag n) :
    S.Valid e i (S.deck L (f (S.pos e M i)) •
      S.pose (S.short L f (S.pos e M i)) (M.d i.base 0)) := by
  rw [pose, ← mul_smul, ← pose, at_pos h v]
  simp

variable (S)

/-- Coherence on patches. -/
lemma short_next {f : S.Tag n → S.Tag n} {R D : ℝ}
    (b : ∀ u, L.size (S.short L f u) ≤ R)
    (sep : Separates L d n (R+D))
    {u u' : S.Tag n} (g : Loop (cx X a))
    (hg : L.size g ≤ D)
    (k : u' = u * S.tagger n g)
    (safe : (S.tagSize L n).Safe D f u') :
    f u = f u' ∧
    cls ℂ d (Loop.arc (S.short L f u * g)) = cls ℂ d (Loop.arc (S.short L f u')) := by
  have eq : f u = f u' := safe u (by
    rw [Gauge.dist_comm,k,Gauge.dist, inv_mul_cancel_left]
    refine le_trans ?_ hg
    unfold Gauge.size; rw [Nat.cast_le]; exact L.map_le _ g)
  have hD : 0 ≤ D := le_trans (by unfold Gauge.size; positivity) hg
  refine ⟨eq,sep.complex L ?_ ((b u').trans (le_add_of_nonneg_right hD)) ?_⟩
  · refine le_trans ?_ (add_le_add (b u) hg)
    exact_mod_cast L.mul ..
  · change S.tagger n _ = S.tagger n _
    rw [map_mul, tag_short, tag_short, eq, mul_assoc, ← k]


/-- Pose recast at a specified endpoint. -/
def poseAt (x : Loop (cx X a)) (z : C.D) (w : X.pt incQ) : Arc (cx X a) w :=
  have : PathConnectedSpace (X.pt incQ) := curve_pathConnected _ _
  open Classical in
  if h : w = S.mark C z then (S.pose x z).cast rfl h
    else x • Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath ..)

lemma poseAt_eq (x : Loop (cx X a)) {z : C.D} {w} (h : w = S.mark C z) :
    S.poseAt x z w = (S.pose x z).cast rfl h := by unfold poseAt; simp [h]

lemma poseAt_smul (x : Loop (cx X a)) (z : C.D) (w : X.pt incQ) :
    S.poseAt x z w = x • S.poseAt 1 z w := by
  unfold poseAt
  split
  · simp [pose,cast_smul]
  · simp

variable {S}

lemma Ends.unique {i : U.I} {x y : X.pt incQ}
    (hx : S.Ends e U i x) (hy : S.Ends e U i y) : x = y :=
  (sect X e).injective (Eq.trans hx (Eq.symm hy))

lemma valid_poseAt (h : S.Agree A) {M : C.Mark U} (v : A.Visits M)
    (i : U.Index n) {w} (hw : S.Ends e U i.base w) (f : S.Tag n → S.Tag n) :
    S.Valid e i (S.deck L (f (S.pos e M i)) •
      S.poseAt (S.short L f (S.pos e M i)) (M.d i.base 0) w) := by
  rw [S.poseAt_eq _ (hw.unique (h.center v _)),← cast_smul]
  exact S.valid_cast _ (valid_long L h v i f)

end Slice
end BSD.Common.TruncPath

end OAI.NumberTheory.BirchSwinnertonDyer
