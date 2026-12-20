module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Joint

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Quartz
open NSA Growth ScaleSeq Igneous Leaf Radio XTR.AEP
open scoped Rack
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {V : A.Obj} {E : EC.Env}

/-- Assign balanced reading based only on the kernel. -/
@[internal] def key (k : Gridlines E) : Block E :=
  ★[b:=aepBatch, q:=pad, I:=Button E,
    f:=(inferInstance : HFinite (Source E)), n:=(inferInstance : Nonempty (Source E))]
    (letI := f; letI := n; enc I b q (fun x y => k (x,y)))

variable {B C : Obj.{0}}

/-- Chosen match. -/
@[internal] def mold (X : Source E ⟶ᵢ B) := key (kernelOf X)

lemma plays (X : Source E ⟶ᵢ B) : Plays X (mold X) := by
  have r := ready E
  standardize with r
  refine Match.same ?_ (row_same X)
  obtain ⟨f,l⟩ := r.encode (row X)
  exact ⟨f, l.trans (add_le_add le_rfl r.margin)⟩

/-- Chip in code's frame. -/
@[internal] def badge (c : Block E) (k : DialKey E) :=
  hpush (XTR.relay (ifst c))⁻¹ (hit k)

@[internal] def hot (c : Block E) : DialKey E := ipair (isnd c) ★(true)
@[internal] def cold (c : Block E) : DialKey E := ipair (XTR.oppSet (isnd c)) ★(false)

/-- Positive chip, blanked at zero rate. -/
@[internal] def beacon (c : Block E) : SongChip E :=
  ★[r:=rate (isnd c), a:=blank E, k:=badge c (hot c)]
    (if r ≤ 0 then fun _ => a else k)

variable (h : Horn E V)

/-- Ray package. -/
def fruit : Gourd E V where
  front k := sun h (key k)
  rear k := moon h (key k)
  legal_front := by legal
  legal_rear := by legal
  red := opack fun k => beacon (key k)
  blue := opack fun k => badge (key k) (cold (key k))

variable {X : Source E ⟶ᵢ B} {Y : Source E ⟶ᵢ C}

private lemma badge_chip (c : Block E) {k : DialKey E} {u : Temp E}
    (e : select k = u) (d : dot u u ≤ Q 972) :
    h.chip (badge c k) = note h (ifst c) u := by
  subst u
  rw [badge,← h.act_chip,h.hit_chip k (soft d), map_inv]
  rfl

private lemma beacon_chip (c : Block E) (s : rate (isnd c) ≤ Q 972) :
    h.chip (beacon c) = sun h c := by
  by_cases u : rate (isnd c) ≤ 0
  · have z : beacon c = opack (fun _ => blank E) := by
      standardize with u; exact ite_eq_left u
    rw [z,h.blank_chip]
    symm
    apply (sun h c).norm_eq_zero.mp
    rw [← sq_eq_zero_iff, ← (sun h c).pair_self,sun_self,gain]
    rw [le_antisymm u (rate_range _).1,mass_zero]
  · have z : beacon c = badge c (hot c) := by
      standardize with u; exact ite_eq_right u
    rw [z,sun]
    apply badge_chip
    · standardize; rfl
    · rwa [dot_red]

private lemma emit (X : Source E ⟶ᵢ B) :
    (fruit h).emit X = beacon (mold X) := by
  change (opack fun k => beacon (key k)) _ = _
  standardize; rfl

/-- When short, positive chip gives positive ray. -/
lemma flashed (s : hH X ≤ Q 971) :
    h.chip ((fruit h).emit X) = (fruit h).pos X := by
  rw [emit]
  exact beacon_chip h _ (by trop [(plays X).rate_bounds])

lemma blanked :
    (fruit h).emit (nilRead (Source E)) = opack (fun _ => blank E) := by
  rw [emit]
  have u : rate (isnd (mold (nilRead (Source E)))) ≤ 0 := by
    apply (plays _).rate_bounds.1.trans
    standardize; exact (H_of_subsingleton _).le
  generalize mold _ = c at u ⊢
  standardize with u
  exact ite_eq_left u

/-- When entropy deficit short, negative chip gives negative ray. -/
lemma smoked (s : info (Source E) - hH X ≤ Q 971) :
    h.chip ((fruit h).absorb X) = (fruit h).neg X := by
  have e : (fruit h).absorb X = badge (mold X) (cold (mold X)) := by
    change (opack fun k => badge (key k) (cold (key k))) _ = _
    standardize; rfl
  rw [e]
  have d : width E - rate (isnd (mold X)) ≤ Q 972 := by
    xtrop +cash [(plays X).rate_good,width_close E]
  change _ = moon h (mold X)
  generalize mold X = c at d ⊢
  rw [moon]
  apply badge_chip
  · standardize; rfl
  · rwa [dot_shade]

/-- Pairing laws for nested readings. -/
lemma nested (f : hFactors X Y) (x : WideArrow X) (y : WideArrow Y) :
    ((fruit h).pos X).pair ((fruit h).pos Y) = mass (hH X) ∧
    ((fruit h).pos X).pair ((fruit h).neg Y) = 0 := by
  have k := plays_below h f y (plays X) (plays Y) (by brief) (by brief)
  refine ⟨k.sun_pair.trans ?_,k.cross⟩
  rw [sun_self,(plays X).gain]

/-- Rays independent of choice of match within description bounds. -/
lemma frame {c : Block E} (k : Plays X c) (x : WideArrow X) (a : Broad c) :
    (fruit h).pos X = sun h c ∧ (fruit h).neg X = moon h c :=
  (plays_below h (.refl _) x (plays X) k (by brief) a).join
    (by rw [k.gain,(plays X).gain])

lemma frame_note {g : Recoder E} {s : MaskBits E}
    (k : Plays X (ipair g s)) (x : WideArrow X) (a : Broad (ipair g s)) :
    (fruit h).pos X = note h g (red s) ∧ (fruit h).neg X = note h g (shade s) := by
  rw [← sun_ipair,← moon_ipair]
  exact frame h k x a

lemma plays_pull {c : Block E} (k : Plays X c) (p : HPerm (Source E)) :
    Plays (opack fun i => X (p i))
      (pullback c (hact (Source E) (Blob E) aepBatch p)) := by
  standardize with k
  refine ⟨k.1.pull p,?_⟩
  rw [(Uniform.equiv p).H_comp X]
  exact k.2

/-- Covariance under source permutations. -/
lemma transported (p : HPerm (Source E)) (x : WideArrow X) (b : Broad p) :
    h.act p ((fruit h).pos (opack fun i => X (p i))) = (fruit h).pos X ∧
    h.act p ((fruit h).neg (opack fun i => X (p i))) = (fruit h).neg X := by
  obtain ⟨a,z⟩ := frame h (plays_pull (plays X) p) (by brief) (by brief)
  rw [a,z]
  exact pull_both h (mold X) (hact _ _ _ p)
