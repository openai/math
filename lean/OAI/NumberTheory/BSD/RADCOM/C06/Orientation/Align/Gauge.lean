module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Align.Deck

/-!
# Gauge readout and pulse

* An oriented sample: live in each copy and with common β.
* Reading a Gauge (orthogonal change of coordinates) between copies.
  Compatible under views (restriction and reindexing).
* Pulse: gap test on edges in two copies. On an oriented sample
  this is a continuous function of the gauge (given β).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF
open Ori Loop
open Equiv (Perm)
open scoped Quaternion

namespace Sample

variable {c d : Set ℕ} {i j k : ℕ} {s t : Sample} {β : ℍ} {σ : Perm ℕ}

def compass (i : c) : Compass (Kind c) where
  pick := Kind.mk i
  shape_pick _ := rfl

def flag (i : c) := (compass i).token

def beta (s : Sample) (i : c) :=
  (flag i).val (s.tr c) (flag i).b

structure Oriented (s : Sample) (c : Set ℕ) (β : ℍ) : Prop extends Bright s (cloud c) where
  live (i : c) : (flag i).Live (s.tr c)
  b (i : c) : s.beta i = β

lemma advance_flag (m : Set.MapsTo σ c d) (i : c) :
    Loop.Anchors (Move.map (advance m)) (flag i) (flag (m.restrict _ _ _ i)) :=
  ⟨rfl,rfl,rfl⟩

/-- Oriented by covering all copies via views. -/
lemma Regular.orient (r : Regular t (cloud d))
    (cover : ∀ j ∈ d, ∃ (s : Sample) (c : Set ℕ) (σ : Perm ℕ) (i : c),
      σ i = j ∧ View s t c d σ ∧ Oriented s c β) :
    Oriented t d β := by
  have k : Bright t (cloud d) := ⟨r, by
    rintro ⟨j,z,n⟩ hx
    obtain ⟨s,c,σ,i,rfl,v,h⟩ := cover j hx
    exact v.matchesPerm.diag h.toBright r (x:=⟨i,z,n⟩) i.2⟩
  refine ⟨k,?_,?_⟩ <;> rintro ⟨j,hj⟩ <;> obtain ⟨s,c,σ,i,rfl,v,h⟩ := cover j hj
  · exact ((v.embeds h.toBright k).live_iff (advance_flag _ i) h.isTrace k.isTrace).mpr (h.live i)
  · exact ((v.embeds h.toBright k).val (advance_flag _ i) (flag i).b).trans (h.b i)

lemma Regular.merge {a b : Set ℕ} (r : Regular t (cloud (a ∪ b)))
    (h : Oriented (t.trim (cloud a)) a β)
    (k : Oriented (t.trim (cloud b)) b β) :
    Oriented t (a ∪ b) β := by
  refine r.orient fun j hj => ?_
  rcases hj with hj|hj
  · exact ⟨_,a,.refl _,⟨_,hj⟩,rfl,view_trim _ Set.subset_union_left,h⟩
  · exact ⟨_,b,.refl _,⟨_,hj⟩,rfl,view_trim _ Set.subset_union_right,k⟩

lemma Oriented.recopy (h : Oriented s c β) (σ : Perm ℕ)
    (r : Regular (s.recopy σ) (cloud (σ ⁻¹' c))) :
    Oriented (s.recopy σ) (σ ⁻¹' c) β := by
  refine r.orient fun j hj => ⟨s,c,σ.symm,⟨σ j,hj⟩,σ.symm_apply_apply j,?_,h⟩
  have v := view_into_recopy (c:=c) (d:=σ ⁻¹' c) (σ:=σ.symm) s (fun x hx => by simpa using hx)
  rwa [Equiv.symm_symm] at v

open Classical in
def gauge (c : Set ℕ) (i j : ℕ) (s : Sample) : Gauge :=
  if h : i ∈ c ∧ j ∈ c then transport (s.tr c) (flag ⟨i,h.1⟩) (flag ⟨j,h.2⟩) else 1

lemma gauge_apply (hi : i ∈ c) (hj : j ∈ c) (s : Sample) :
    gauge c i j s = transport (s.tr c) (flag ⟨i,hi⟩) (flag ⟨j,hj⟩) :=
  dite_eq_left ⟨hi,hj⟩

lemma measurable_gauge (c : Set ℕ) (i j : ℕ) : Measurable (gauge c i j) := by
  unfold gauge
  split
  · exact (measurable_transport _ _).comp (continuous_tr c).measurable
  · exact measurable_const

lemma Oriented.mul (h : Oriented s c β) (hi : i ∈ c) (hj : j ∈ c) (hk : k ∈ c) :
    gauge c i j s * gauge c j k s = gauge c i k s := by
  rw [gauge_apply hi hj,gauge_apply hj hk,gauge_apply hi hk]
  exact transport_mul (h.live _) (h.live _) (h.live _)

lemma Oriented.self (h : Oriented s c β) (hi : i ∈ c) : gauge c i i s = 1 := by
  rw [gauge_apply hi hi]
  exact transport_self (h.live _)

lemma View.gauge_eq (v : View s t c d σ)
    (h : Bright s (cloud c)) (k : Bright t (cloud d))
    (hi : i ∈ c) (hj : j ∈ c) : gauge d (σ i) (σ j) t = gauge c i j s := by
  rw [gauge_apply hi hj,gauge_apply (v.maps hi) (v.maps hj)]
  exact (v.embeds h k).transport_eq (advance_flag _ ⟨i,hi⟩) (advance_flag _ ⟨j,hj⟩)
    h.isTrace k.isTrace

end Sample

/-- Three gap channels. -/
inductive Channel
| plain (src : Color)
| phased
deriving DecidableEq

namespace Channel

instance : Fintype Channel :=
  ⟨{plain .E,plain .M,phased}, by rintro (⟨_ | _⟩|_) <;> simp⟩

@[simp] def src : Channel → Color
  | plain z => z
  | phased => .M

@[simp] def phase : Channel → ℍ
  | plain _ => 1
  | phased => qi

variable (r : Channel)

/-- Position. -/
def point (i n : ℕ) : Pos := ⟨i,r.src,n⟩

@[simp] lemma copy_point (i n) : (r.point i n).copy = i := rfl
@[simp] lemma src_point (i n) : (r.point i n).src = r.src := rfl
@[simp] lemma n_point (i n) : (r.point i n).n = n := rfl

lemma probes (i j m) :
    (r.point i 0).face.Probes (r.point j m).face r.phase := by
  cases r
  · exact .one (by simp)
  · exact .i (by simp) (by simp)

/-- Channel gap readout, between position 0 on one copy
and position m on the other. -/
def pulse (i j m : ℕ) (f : HMat ℕ → ℝ) : ℝ :=
  (r.point i 0).face.test (r.point j m).face r.phase f

/-- Expected second-copy B-value, given gauge. -/
def moved (β : ℍ) (g : Gauge) := g β * star (g 1)

/-- Pulse as function of gauge. -/
def level (β : ℍ) (g : Gauge) : ℝ :=
  let val : ℍ :=
    match r with
    | plain .E => star (g 1) * 1
    | plain .M => star (moved β g) * β
    | phased => star (moved β g) * (qi * (β * star qi))
  2 * (2 - val.re * 2)

lemma continuous_level (β : ℍ) : Continuous (r.level β) := by
  unfold level moved
  rcases r with ⟨_ | _⟩|_
  all_goals dsimp only; fun_prop

open Moves

variable {α : Type*} [Moves α]

def word (S T : Token α) : List α :=
  match r with
  | plain .E => [rv T.x,S.x]
  | plain .M => [rv T.b,S.b]
  | phased => [rv T.b,S.i,S.b,rv S.i]

lemma walk (S T : Token α) : Walk r.src (r.word S T) r.src := by
  rcases r with ⟨_ | _⟩|_ <;> simp [word]

lemma computation {S T : Token α} {t : List α → ℝ} {β : ℍ}
    (h : S.Live t) (k : T.Live t)
    (bs : S.val t S.b = β) (bt : T.val t T.b = β) :
    2 * (2 - t (r.word S T)) = r.level β (transport t S T) := by
  let g := transport t S T
  have x : S.val t T.x = g 1 := by
    simpa [k.val_x] using (transport_eval h k T.wx).symm
  have b : S.val t T.b = moved β g := by
    have e : g β = S.val t T.b * g 1 := by
      simpa [bt,k.val_x,x] using transport_eval h k (T.wb.append T.wx)
    rw [moved,e,mul_assoc]
    simp [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  have z := h.eval_re (r.walk S T)
  rw [← div_mul_cancel₀ (t (r.word S T)) (by norm_num : (2:ℝ) ≠ 0), ← z]
  rcases r with ⟨_ | _⟩ | _
  all_goals simp only [word,Token.eval_cons,Token.eval_nil,mul_one,
    h.val_rv,x,b,h.val_x,h.val_i,bs,level,g]

end Channel

/-- Plain pulses zero and phased pulse positive. -/
structure Lit (f : Channel → ℝ) : Prop where
  zero (z : Color) : f (.plain z) = 0
  pos : 0 < f .phased

namespace Sample

variable {c : Set ℕ} {s : Sample} {β : ℍ}

def pin (i : c) (z : Color) (n : ℕ) : Tile (Kind c) := ⟨⟨i,z⟩,n⟩

lemma pin_disjoint (i j : c) (z) {m} (d : (i:ℕ) ≠ j ∨ 0 ≠ m) :
    Disjoint (pin i z 0).supp (pin j z m).supp :=
  disjoint_tile.mpr fun e => d.elim (fun h => h (congrArg Pos.copy e))
    (fun h => h (congrArg Pos.n e))

lemma pulse_pin (r : Channel) (i j : c) (m) (f) :
    r.pulse i j m f = (pin i r.src 0).face.test (pin j r.src m).face r.phase f := by
  have e (i : c) (n) : (r.point i n).face = (pin i r.src n).face := rfl
  rw [Channel.pulse,e,e]

lemma Bright.pulse (h : Bright s (cloud c)) (r : Channel) (i j : c) {m}
    (d : (i:ℕ) ≠ j ∨ 0 ≠ m) :
    r.pulse i j m s.v = 2 * (2 - s.tr c (r.word (flag i) (flag j))) := by
  rw [pulse_pin,tr]
  have u := h.testsPair (pin i r.src 0) (pin j r.src m)
  have ds := pin_disjoint i j r.src d
  rcases r with ⟨_ | _⟩|_
  · rw [Channel.phase,h.skeleton.test_one u ds rfl]; rfl
  · rw [Channel.phase,h.skeleton.test_one u ds rfl]; rfl
  · rw [Channel.phase,h.skeleton.test_i u ds rfl rfl (k:=⟨i,.M⟩) rfl]; rfl

lemma Oriented.pulse (h : Oriented s c β) (r : Channel) {i j m}
    (hi : i ∈ c) (hj : j ∈ c) (d : i ≠ j ∨ 0 ≠ m) :
    r.pulse i j m s.v = r.level β (gauge c i j s) := by
  rw [gauge_apply hi hj]
  exact (h.toBright.pulse r ⟨_,hi⟩ ⟨_,hj⟩ d).trans
    (r.computation (h.live _) (h.live _) (h.b _) (h.b _))

lemma Bright.pulse_nonneg (h : Bright s (cloud c)) (z : Color) {i} (hi : i ∈ c) :
    0 ≤ (Channel.plain z).pulse i i 1 s.v := by
  let j : c := ⟨_,hi⟩
  change 0 ≤ (Channel.plain z).pulse j j 1 s.v
  rw [pulse_pin,Channel.src,Channel.phase]
  exact h.skeleton.one_nonneg (h.testsPair _ _) (pin_disjoint _ _ _ (.inr (by decide))) rfl

lemma Bright.live_of_lit (h : Bright s (cloud c)) (i : c)
    (l : Lit (fun r => r.pulse i i 1 s.v)) :
    (flag i).Live (s.tr c) := by
  refine h.skeleton.live (compass i) fun z =>
    ⟨pin i z 0,pin i z 1,s.v,rfl,rfl,pin_disjoint _ _ _ (.inr (by decide)),
      h.testsPair _ _, ?_,?_⟩
  · have := l.zero z
    rwa [pulse_pin,Channel.src,Channel.phase] at this
  · rintro rfl
    have := l.pos
    rwa [pulse_pin,Channel.src,Channel.phase] at this

lemma Bright.orient_singleton {i : ℕ} (h : Bright s (cloud {i}))
    (l : Lit (fun r => r.pulse i i 1 s.v)) :
    ∃ β, Oriented s {i} β ∧ Lit (fun r => r.level β 1) := by
  let hi := Set.mem_singleton i
  let β := s.beta (c:={i}) ⟨i,hi⟩
  have k : Oriented s {i} β := by
    refine ⟨h,?_,?_⟩
    · rintro ⟨j,hj⟩; obtain rfl := Set.mem_singleton_iff.mp hj
      exact h.live_of_lit ⟨_,hj⟩ l
    · rintro ⟨j,hj⟩; obtain rfl := Set.mem_singleton_iff.mp hj
      rfl
  have e (r : Channel) : r.pulse i i 1 s.v = r.level β 1 := by
    rw [k.pulse r hi hi (.inr (by decide)),k.self hi]
  exact ⟨_,k,funext e ▸ l⟩

end Sample
end OAI.NumberTheory.BSD.RADCOM.SF
