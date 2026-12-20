module

public import OAI.NumberTheory.BSD.C14.Separate.Stabilize
public import OAI.NumberTheory.BSD.C14.Separate.Quant
import OAI.NumberTheory.BSD.C14.Separate.Absorb

/-!
# Finish separation given seed flags with three key properties

`Starter` is the interface left to establish using archimedean bin readings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness HeckeWeil.AR

variable {u : Param} {d : ℕ}

def pulse (x : TapeBits → Fin d → ℕ) (z : Site u d) : TapeBits → u.Γ :=
  fun w => ∑ i, x w i • z i

lemma pulse_dep {x : TapeBits → Fin d → ℕ} {J : Set ℕ} (hx : DependsOn x J) (z : Site u d) :
    DependsOn (pulse x z) J := by
  intro _ _ h; unfold pulse; rw [hx h]

variable {σ : Type*} {B : Bank σ} {V : Type*}

/-- Starting point for the separator. -/
structure Starter (M : Market B V) (s : Seed) (m : Gauge B)
    (y : Reg u.Γ) (a : V → B.X) : Prop where
  candidate (v) : Candidate B y.bits (a v)
  stable (v) : Stable s m y y.bits (a v) 0.0001
  motion (b : Reg (Fin s.m)) : Disjoint y.bits b.bits →
    ∃ t, 0.05 ≤ move B (y.subGate fun w => (b w).val • t)
      (M.price y.bits (fun v => quant u (a v)))
  listed ⦃I J : Finset ℕ⦄ (hy : y.bits ⊆ I)
      ⦃p : V → B.X⦄ (hp : ∀ v, Feasible s m y (a v) I (p v)) (hd : Disjoint I J)
      ⦃d : ℕ⦄ ⦃w e b r : ℝ⦄ (h : Fits s u u.D d w e b r)
      ⦃x : TapeBits → Fin d → ℕ⦄ (hx : DependsOn x J) (hb : ∀ w i, (x w i : ℝ) ≤ b) :
    Listed M (I ∪ J) (2 * s.C / Real.sqrt w) (1/r) Finset.univ
      (fun z : Site u d => fun v => B.act (y.subGate (pulse x z)) (quant u (p v)))

/-- Detection with one external register implies detection with any other. -/
private lemma detects (e : Separator u B) {k : ℕ} (b : Reg (Fin k))
    (hd : Disjoint e.I b.bits) (t : u.Γ)
    (h : 0.001 ≤ len e.X - len (e.X ⊓ e.translate fun w => (b w).val • t)) :
    e.Detects k := by
  intro b' hd'
  refine ⟨t, ?_⟩
  obtain ⟨g,hg,hb⟩ := b.balanced.exists_gate_on (I := ↑(b.bits ∪ b'.bits : Finset ℕ))
    b'.balanced (b.dep.mono Finset.subset_union_left) (b'.dep.mono Finset.subset_union_right)
  have disj := Finset.disjoint_union_right.mpr ⟨hd,hd'⟩
  have fix := e.here.gate_fix hg (disjoint_bits.mpr disj.symm)
  let f (w : TapeBits) := (b w).val • t
  have ctl : e.y.Control f := (Reg.control_reg (hd.mono_left e.sub)).map (fun i => i.val • t)
  have eq : (fun w => (b' w).val • t) = f ∘ g := by
    funext w; dsimp only [f, Function.comp]; rw [hb]
  have hm := ctl.subGate_mul (hg.mono fun _ i j => Finset.disjoint_left.mp disj (e.sub j) i)
  rwa [eq, Separator.translate, ← (B.gate g).len_eq (_ ⊓ _), map_inf, fix,
    ← RIso.mul_apply, ← map_mul, ← hm, map_mul, RIso.mul_apply, fix]

variable {M : Market B V} {s : Seed} {m : Gauge B} {y : Reg u.Γ}
  {a p : V → B.X} {I : Finset ℕ}

private lemma Candidate.step {x : B.X} (h : Candidate B I x) :
    B.Step (bits I) (quant u x) := step_quant u h.on_bits h.neutral

private lemma span (h : Starter M s m y a) (hy : y.bits ⊆ I)
    (hp : ∀ v, Feasible s m y (a v) I (p v))
    {J : Finset ℕ} (hd : Disjoint I J) ⦃w e b r : ℝ⦄ (fit : Fits s u u.D d w e b r)
    (x : TapeBits → Fin d → ℕ) (hx : DependsOn x J) (hb : ∀ w i, (x w i : ℝ) ≤ b)
    {F : B.X} (hF : F = M.price I (fun v => quant u (p v)))
    {t ρ : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) (hρ : ρ ∈ Set.Ioc (0:ℝ) 1)
    (hreg : Regular F ρ t)
    (T : Test M (I ∪ J) u u.D d (2 * s.C / Real.sqrt w) (1/r)) :
    T.mass (fun z => B.gate (y.subGate (pulse x z)) (cut F t)) ≤
      len (cut F t) + (1000 * ρ + 3 * (1/r) / ρ) := by
  have hi : Input B I (fun v => quant u (p v)) := fun v => (hp v).step
  have hxF : Boxed F := hF.symm ▸ M.boxed hi (fun v => boxed_quant _ _)
  have lF : -(1/r) ≤ len F := by
    rw [hF]
    apply M.lower hi
    intro v
    apply le_trans _ ((hp v).boxed.quant_len u (hp v).trace).1
    money only [fit.τ_le, fit.big]
  refine (T.span hxF lF (h.listed hy hp hd fit hx hb)
    (fun z => y.subGate (pulse x z)) ?_ ht hρ.1 hρ.2).trans ?_
  · intro z
    have hg : (y.subGate (pulse x z)).On (↑(I ∪ J : Finset ℕ)) :=
      Reg.subGate_on (fun _ i => Finset.mem_union_left _ (hy i))
        ((pulse_dep hx z).mono Finset.subset_union_right)
    rw [M.act (hi.mono Finset.subset_union_left) hg,
      M.extend hi Finset.subset_union_left, hF]
  · rw [← add_assoc]
    exact add_le_add hreg le_rfl

private lemma survives (h : Starter M s m y a) (hy : y.bits ⊆ I)
    (hp : ∀ v, Feasible s m y (a v) I (p v))
    (b : Reg (Fin s.m)) (hd : Disjoint I b.bits) :
    ∃ t, 0.04 ≤ move B (y.subGate fun w => (b w).val • t)
      (M.price I (fun v => quant u (p v))) := by
  have ha : Input B y.bits (fun v => quant u (a v)) := fun v => (h.candidate v).step
  have close : d1 (M.price y.bits (fun v => quant u (a v)))
      (M.price I (fun v => quant u (p v))) ≤ 2 * 0.0002 := by
    rw [← M.extend ha hy]
    refine M.d1_bound (ha.mono hy) (fun v => (hp v).step) fun v => ?_
    apply (to_d1 ..).trans
    apply (dist_triangle4 _ (a v) (p v) _).trans
    rw [dist_comm (a v), dist_comm (p v) (quant u (p v))]
    apply (add_le_add (add_le_add ((h.candidate v).boxed.dist_quant u)
      (hp v).dist) ((hp v).boxed.dist_quant u)).trans
    money only
  obtain ⟨t,ht⟩ := h.motion b (hd.mono_left hy)
  refine ⟨t, ?_⟩
  have bound := ht.trans ((move_le _ _ _ _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left close (by norm_num))))
  linarith only [bound]

private lemma stable_rounded {x : B.X} (hx : Boxed x) (hs : Stable s m y I x (τ u))
    (c : Probe u) (h : Disjoint I c.J) :
    move B (c.gate y) (cadd (quant u x) (c.score s m)) ≤ 3 * τ u := by
  have a : move B (c.gate y) (cadd x (c.score s m)) ≤ τ u := (to_d1 ..).trans (hs c h)
  apply (move_cadd_le _ _ x _ (c.score s m)).trans
  rw [dist_self]; linarith only [a,hx.dist_quant u]

lemma Starter.finish [Finite V] (h : Starter M s m y a) (hs : s.Active u) :
    ∃ e : Separator u B, Target M m s e := by
  obtain ⟨I,p,hy,hp,hstable⟩ := stabilize_all h.candidate h.stable
  obtain ⟨b,hd⟩ := Reg.exists_disjoint
    (show Nat.card (Fin s.m) = 2 ^ s.start by rw [Nat.card_fin]; exact dy_eq _) I
  obtain ⟨δ,hm⟩ := survives h hy hp b hd.symm
  have pi : Input B I (fun v => quant u (p v)) := fun v => (hp v).step
  let F := M.price I (fun v => quant u (p v))
  have hF : Boxed F := M.boxed pi (fun v => boxed_quant ..)
  have r₁ : 1 / u.X ∈ Set.Ioc (0:ℝ) 1 := ⟨by money only, by money only⟩
  have r₂ : 1 / Real.sqrt s.t ∈ Set.Ioc (0:ℝ) 1 := ⟨by money only, by money only⟩
  have r₃ : 1 / u.X^20 ∈ Set.Ioc (0:ℝ) 1 := ⟨by money only, by money only⟩
  obtain ⟨t,ht,l₁,l₂,l₃,hdet⟩ := select hF hm r₁ r₂ r₃
  let e : Separator u B := ⟨I,y,cut F t,hy,M.supp pi t⟩
  refine ⟨e, {
    priced := ⟨_, pi, fun v => boxed_quant .., t, ht, rfl⟩
    absorbs := M.absorbs m hs e pi l₁ rfl fun c hc v =>
      stable_rounded (hp v).boxed (hstable v) c hc
    detects := detects e b hd.symm δ hdet
    small := ?_
    many := ?_ }⟩
  · intro b' hd' T
    let x : TapeBits → Fin 1 → ℕ := fun w _ => (b' w).val
    have pul (z : Site u 1) : (fun w => (b' w).val • z 0) = pulse x z := by
      funext w; simp [pulse,x]
    simp_rw [pul]
    have hx : DependsOn x b'.bits := b'.dep.map (fun i _ => i.val)
    apply (span h hy hp hd' hs.small x hx (fun w _ => Nat.cast_le.mpr (b' w).isLt.le)
      rfl ht r₂ l₂ T).trans
    apply add_le_add le_rfl
    money only
  · intro r hd' w hw hw' T
    let x : TapeBits → Fin u.d → ℕ := fun w i => (r w i).val
    have pul (z : Site u u.d) : (fun w => horiz z (r w)) = pulse x z := by
      funext w; simp [pulse,horiz,x]
    simp_rw [pul]
    have hx : DependsOn x r.bits := r.dep.map (fun y i => (y i).val)
    apply (span h hy hp hd' (hs.large hw hw') x hx (fun w i => Nat.cast_le.mpr (r w i).isLt.le)
      rfl ht r₃ l₃ T).trans
    apply add_le_add le_rfl
    money only

end OAI.NumberTheory.BSD.C14.Separate
