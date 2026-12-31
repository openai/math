module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Peal

/-!
# Propagation of speed through coefficient extensions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
namespace Local

variable {E : Point}

section

variable {X : Type} [AddCommGroup X] [Module E.R X]

/-- Moves depth by an amount between `a` and `b`. -/
structure Runs (t : ℝ) (A : ℝ → Submodule E.R X) (f : Module.End E.R X) (a b : ℝ) : Prop where
  gain {d : ℝ} {x} : x ∈ A d → f x ∈ A (d+a)
  toll {d : ℝ} {x} : d ≤ t → f x ∈ A d → x ∈ A (d-b)

namespace Runs

variable {t a b : ℝ} {A : ℝ → Submodule E.R X} {f : Module.End E.R X}

theorem boost (r : Runs t A f a b) {d} {x} (hx : x ∈ A d) (n : ℕ) :
    (f^n) x ∈ A (d+n*a) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply,Nat.cast_succ,add_mul,one_mul, ← add_assoc]
    exact r.gain ih

theorem cost (r : Runs t A f a b) (hb : 0 ≤ b) {d} (hd : d ≤ t) (n : ℕ)
    {x} (hx : (f^n) x ∈ A d) : x ∈ A (d-n*b) := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul, ← sub_sub]
    rw [pow_succ,Module.End.mul_apply] at hx
    exact r.toll ((sub_le_self _ (mul_nonneg (by positivity) hb)).trans hd) (ih hx)

variable {Y Z : Type} [AddCommGroup Y] [AddCommGroup Z] [Module E.R Y] [Module E.R Z]
variable {B : ℝ → Submodule E.R Y} {C : ℝ → Submodule E.R Z}
variable {g : Module.End E.R Y} {h : Module.End E.R Z}

/-- Across an extension, arbitrarily many steps suffer at most a one-step loss.
Both directions. Only need that the middle action preserves depth. -/
theorem transfer (rf : Runs t A f a b) (rh : Runs t C h a b)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    {i : X →ₗ[E.R] Y} {j : Y →ₗ[E.R] Z}
    (row : ∀ d, TailRow (A d) (B d) (C d) i j)
    (anti : Antitone B)
    (left : ∀ x, i (f x) = g (i x))
    (right : ∀ y, j (g y) = h (j y))
    (keep : ∀ {d y}, y ∈ B d → g y ∈ B d) (n : ℕ) :
    Runs t B (g^n) (n*a-a) (n*b+b) := by
  have eq (m : ℕ) (y) : j ((g^m) y) = (h^m) (j y) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',pow_succ', Module.End.mul_apply,right,ih, Module.End.mul_apply]
  constructor
  · intro d y hy
    induction n with
    | zero =>
      rw [pow_zero,Module.End.one_apply,Nat.cast_zero,zero_mul]
      exact anti (by linarith) hy
    | succ n ih =>
      obtain ⟨x,s⟩ := (row (d+n*a)).middle (y := (g^n) y)
        (by rw [eq]; exact rh.boost ((row d).right hy) n)
      have hx : x ∈ A (d+(n*a-a)) := by
        apply (row _).left.mp
        have s' : _ ∈ B (d+(n*a-a)) := anti (by linarith) s
        simpa only [sub_sub_cancel] using sub_mem ih s'
      have good := (row _).left.mpr (rf.gain hx)
      rw [left,add_assoc,sub_add_cancel] at good
      rw [pow_succ',Module.End.mul_apply, Nat.cast_succ,add_mul,one_mul,add_sub_cancel_right]
      simpa only [map_sub, sub_add_cancel] using add_mem (keep s) good
  · intro d y hd hy
    induction n generalizing y with
    | zero =>
      rw [pow_zero,Module.End.one_apply] at hy
      rw [Nat.cast_zero,zero_mul]
      exact anti (by linarith) hy
    | succ n ih =>
      have slow := rh.cost hb hd (n+1) (x := j y) (by rw [← eq]; exact (row d).right hy)
      obtain ⟨x,s⟩ := (row _).middle slow
      rw [pow_succ,Module.End.mul_apply] at hy
      have prev := ih hy
      rw [show (n:ℝ)*b+b = (n.succ:ℝ)*b by push_cast; ring] at prev
      have ok : i (f x) ∈ B (d-n.succ*b) := by
        rw [left]
        simpa only [map_sub,sub_sub_cancel] using sub_mem prev (keep s)
      have sz := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n.succ) hb
      have hx := (row _).left.mpr (rf.toll ((sub_le_self _ sz).trans hd) ((row _).left.mp ok))
      rw [← sub_sub]
      simpa only [sub_add_cancel] using add_mem (anti (sub_le_self _ hb) s) hx

end Runs
end

variable {p : ℕ} [Fact p.Prime] {a b : ℝ}

/-- A tilted scalar at speeds everywhere within a target interval. -/
structure Paced (z : Tone p) (a b : ℝ) : Prop where
  lower : 0 ≤ a
  le : a ≤ b
  nz (x : Ray p) : z x ≠ 0
  fast (x : Ray p) : a ≤ x.h * tv (z x)
  slow (x : Ray p) : x.h * tv (z x) ≤ b

theorem paced (p : ℕ) [Fact p.Prime] (ha : 0 ≤ a) (lt : a < b) :
    ∃ z : Tone p, Paced z a b := by
  obtain ⟨z,h⟩ := Tone.slide p ha lt
  exact ⟨z,ha,lt.le,fun x => (h x).1,fun x => (h x).2.1.le,fun x => (h x).2.2.le⟩

theorem Paced.root {z : Tone p} (h : Paced z a b) (M : ℝ) :
    ∃ (N : ℕ) (_ : 0 < N) (_ : M < N) (w : Tone p), w^N = z ∧ Paced w (a/N) (b/N) := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt M
    (show (1:ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt)
  let N := p^m
  have hN : 0 < N := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨w,e⟩ := (iterateFrobeniusEquiv (Tone p) p m).surjective z
  change w^N = z at e
  subst z
  have pos : (0:ℝ) < N := by positivity
  have nz (x) : w x ≠ 0 := by
    intro eq
    apply h.nz x
    rw [Steps.pow_apply,eq,zero_pow hN.ne']
  have eq (x : Ray p) :
      x.h * tv ((w^N) x) = x.h * tv (w x) * N := by
    rw [Steps.pow_apply,tv_pow (nz x)]
    ring
  exact ⟨N,hN,by simpa [N] using hm, w,rfl,div_nonneg h.lower pos.le,
    div_le_div_of_nonneg_right h.le pos.le,nz,
    fun x => (div_le_iff₀ pos).mpr ((h.fast x).trans (eq x).le),
    fun x => (le_div_iff₀ pos).mpr ((eq x).ge.trans (h.slow x))⟩

namespace Peal

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {B : Spools E.R D} (v : Peal B p) {M : Coef}

def Pacemaker (M : Coef) : Prop :=
  ∀ (hm : PPrimary p M) {z : Tone p} {a b : ℝ}, Paced z a b →
    Runs v.t (v.deep M) (v.beam hm (Light.lift z)) a b

theorem pace_step (q : Crack p M)
    (hl : PPrimary p q.L) (hr : PPrimary p q.R)
    (l : v.Pacemaker q.L) (r : v.Pacemaker q.R) : v.Pacemaker M := by
  intro hm z a b h
  have rough (ε : ℝ) (he : 0 < ε) :
      Runs v.t (v.deep M) (v.beam hm (Light.lift z)) (a-ε) (b+ε) := by
    obtain ⟨N,pos,big,w,e,hw⟩ := h.root (b/ε)
    have js := (l hl hw).transfer (r hr hw) hw.lower (hw.lower.trans hw.le)
      (v.row q) (v.stretch M).anti (v.natural hl hm _ _) (v.natural hm hr _ _)
      (fun hx => v.keep hm _ hx) N
    have n : (0:ℝ) < N := by positivity
    rw [← map_pow, ← map_pow,e,mul_div_cancel₀ _ n.ne',mul_div_cancel₀ _ n.ne'] at js
    have small : b/N < ε := by rwa [div_lt_iff₀ n,mul_comm, ← div_lt_iff₀ he]
    constructor
    · intro d x hx
      exact (v.stretch M).anti (by linarith [hw.le]) (js.gain hx)
    · intro d x hd hx
      exact (v.stretch M).anti (by linarith) (js.toll hd hx)
  constructor
  · intro d x hx
    apply (v.stretch M).freeze
    intro ε he
    rw [add_sub_assoc]
    exact (rough ε he).gain hx
  · intro d x hd hx
    apply (v.stretch M).freeze
    intro ε he
    rw [sub_sub]
    exact (rough ε he).toll hd hx

theorem pace (base : ∀ N : Coef, (∀ x : N, p • x = 0) → v.Pacemaker N)
    (hm : PPrimary p M) : v.Pacemaker M :=
  crack_induction _ base (fun _ q _ => v.pace_step q) hm

end Peal

namespace Paced

variable {z : Tone p} {U : Sector p} {c : TiltO p}

theorem dvd (h : Paced z a b) (fast : ∀ x ∈ U, b ≤ x.h * tv c) :
    Light.lift z ∣ U.ind * Light.teich c := by
  classical
  rw [Steps.dvd_iff]
  intro x
  rw [Light.lift_apply,Steps.mul_apply,Sector.ind_apply]
  split
  · next hx =>
      rw [one_mul]
      exact map_dvd (WittVector.teichmuller p)
        (dvd_of_tv_le (h.nz x)
          (le_of_mul_le_mul_left ((h.slow x).trans (fast x hx)) x.h_pos))
  · rw [zero_mul]; exact dvd_zero _

theorem dvd_rev (h : Paced z a b) (hc : c ≠ 0) (slow : ∀ x ∈ U, x.h * tv c ≤ a) :
    Light.teich c ∣ U.ind * Light.lift z := by
  classical
  rw [Steps.dvd_iff]
  intro x
  rw [Steps.mul_apply,Sector.ind_apply,Light.lift_apply]
  split
  · next hx =>
      rw [one_mul]
      exact map_dvd (WittVector.teichmuller p)
        (dvd_of_tv_le hc (le_of_mul_le_mul_left ((slow x hx).trans (h.fast x)) x.h_pos))
  · rw [zero_mul]; exact dvd_zero _

end Paced

theorem tempo_of_paced {X : Type} [AddCommGroup X] [Module E.R X]
    {deep : ℝ → Submodule E.R X} {t : Stalks.Depth}
    {τ : Light p →+* Module.End E.R X}
    (s : Stretch t.1 deep)
    (r : ∀ {z a b}, Paced z a b → Runs t.1 deep (τ (Light.lift z)) a b) :
    Tempo t deep τ where
  send U _ _ fast x := by
    change _ ∈ (⊥ : Submodule E.R X)
    rw [← s.zero]
    apply s.freeze
    intro ε he
    rcases le_total (t.1-ε) 0 with i|i
    · rw [s.all_of i]; trivial
    obtain ⟨z,h⟩ := paced p i (sub_lt_self t.1 he)
    obtain ⟨w,eq⟩ := h.dvd fast
    rw [eq,map_mul,Module.End.mul_apply]
    simpa only [zero_add] using (r h).gain (d:=0) (x:=τ w x) (by rw [s.all]; trivial)
  ker U c hc d _ le slow x kill := by
    apply s.freeze
    intro ε he
    obtain ⟨z,h⟩ := paced p (sub_nonneg.mpr le) (lt_add_of_pos_right _ he)
    obtain ⟨w,eq⟩ := h.dvd_rev hc slow
    rw [show d-ε = t.1-(t.1-d+ε) by ring]
    apply (r h).toll le_rfl
    rw [← Module.End.mul_apply,← map_mul,mul_comm _ U.ind,eq,
      mul_comm _ w,map_mul,Module.End.mul_apply,kill,map_zero]
    exact zero_mem _
  image U c hc d hd le slow x hx := by
    let M := (τ (Light.teich c)).range.comap (τ U.ind)
    have cm : E.Compact (M : Set X) :=
      s.stone.comap s.stone (s.stone.linear_range _) _
    exact s.fill hd le cm (by
      intro ε he
      obtain ⟨z,h⟩ := paced p hd (lt_add_of_pos_right _ he)
      obtain ⟨w,eq⟩ := h.dvd_rev hc slow
      refine ⟨τ (Light.lift z),?_,?_,?_⟩
      · rintro _ ⟨y,rfl⟩
        exact ⟨τ w y, by rw [← Module.End.mul_apply,← map_mul,
          ← eq,map_mul,Module.End.mul_apply]⟩
      · rintro _ ⟨y,rfl⟩
        simpa only [zero_add] using (r h).gain (d:=0) (x:=y) (by rw [s.all]; trivial)
      · intro y hy
        rw [LinearMap.mem_ker] at hy
        exact (r h).toll le_rfl (by rw [hy]; exact zero_mem _)
    ) hx

theorem Peal.tuned {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {B : Spools E.R D} (v : Peal B p) {M : Coef}
    (base : ∀ N : Coef, (∀ x : N, p • x = 0) → v.Pacemaker N)
    (hm : PPrimary p M) :
    Tuned v.S v.depth (v.word M) (v.deep M) :=
  ⟨v.firm M,_,v.flash hm,tempo_of_paced (v.stretch M) (v.pace base hm hm)⟩
