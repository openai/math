module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Core
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Walk

/-!
# Multiplexing spools from packets

As in `../Template/Walk`: realize abstract codes by visits at center
and remote packets, yielding walks with decoding. Small overlap in
the private setup (avoid editing high-fan-out module).
Here we keep separate encoding and decoding for a `Spool`, and
show the stronger multiplexing property by **switching grids**.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon

open OC Filter Oscillator

variable {p : ℕ} [Fact p.Prime] {s : Scale} {f : Frame s}

open Template
open ArithmeticIntersections.Literal (Sheet SheetDom stageImage)
variable {S : Reel.StudyOf p} {A : S.Star} {l : Lot A}

/-- A spool configured to use a walk's grids with a given bandwidth unit. -/
structure Setup (w : Walk l s) where
  encode : w.c.J → Post s (QpBar p)
  decode : w.c.J → Post s (QpBar p)

abbrev Setup.spool {w : Walk l s} (u : Setup w) (d : ℕ) : Spool p s where
  J := w.c.J
  encode := u.encode
  decode := u.decode
  grid := w.c.grid
  step i := d * s.K i

namespace Spinning

-- Internal spools.
variable {ρ H : ℝ} {n r : ℕ} (c : Sheet.Packet l.core l.atPt l.collar ρ H n r)

private abbrev visits {i : s.ι} (k : Chair i) :=
  render (i := i) (c.center k) c.node

private def visitGrid (l : Lot A) {Ω : Type} (v : Ω → SheetDom A) : Grid (QpBar p) Ω where
  band d :=
    { carrier := {x | ∃ f ∈ l.core.space d, ∀ t, algebraMap _ _ (x t) = f (v t)}
      zero_mem' := ⟨0, (l.core.space d).zero_mem, fun _ => map_zero _⟩
      add_mem' := by
        rintro x y ⟨f, hf, e⟩ ⟨g, hg, k⟩
        refine ⟨_, (l.core.space d).add_mem hf hg, fun t => ?_⟩
        simp only [Pi.add_apply, map_add, e, k]
      smul_mem' := by
        rintro c x ⟨f, hf, e⟩
        refine ⟨_, (l.core.space d).smul_mem (algebraMap _ _ c) hf, fun t => ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, e] }
  mono := by
    rintro d e h x ⟨f, hf, k⟩
    exact ⟨_, l.core.mono h hf, k⟩
  const d v := ⟨_, l.core.const d (algebraMap _ _ v), fun _ => rfl⟩
  mul := by
    rintro d e x y ⟨f, hf, m⟩ ⟨g, hg, n⟩
    refine ⟨_, l.core.mul hf hg, fun t => ?_⟩
    rw [map_mul, m, n]; rfl

private abbrev walk : Walk l s where
  c := { J := Fin r
         grid := fun k => visitGrid l (visits c k)
         route := fun _ _ _ _ => 0 }
  anchor := c.anchor
  visit := visits c
  anchor_mem j := (c.anchor_in j).2
  anchor_core j := (c.anchor_in j).1
  core_mem := by
    rintro i k (_ | ⟨j, u⟩)
    · exact c.center_in k
    · exact (c.node_in j u).1
  anchor_over := eventually_map.mp c.anchor_over
  over := by
    filter_upwards [eventually_map.mp c.center_over, eventually_map.mp c.node_over] with
      E e v i k
    rintro (_ | ⟨j, u⟩)
    · exact e k
    · exact v ..
  band := by
    intro i k f d hf x hx
    exact ⟨_, hf, hx⟩

private abbrev gear : Setup (walk (s := s) c) where
  encode j _ k a := descend (c.port k (c.node j a))
  decode j _ k a := descend (c.decode k j a)

private lemma sounds (f : Frame s) (x : Post s (Cp p))
    (over : ∀ᶠ E in stages p, ∀ i k a, x i k a ∈ stageImage E)
    (bound : ∀ i k a, ‖x i k a‖ ≤ Real.exp (H * s.K i)) :
    Post.Sound f (fun i k a => descend (x i k a)) (-(H * f.m)) where
  fixed := over.mono fun _ h => .of_forall fun _ _ _ => descend_mem (h ..)
  cost ε he := by
    obtain ⟨_, h⟩ := over.exists
    filter_upwards [f.mul_k] with i eq k a
    change ‖descend (x i k a)‖ ≤ Real.exp _
    rw [← norm_algebraMap' (Cp p), descend_eq (h i k a)]
    refine (bound ..).trans (Real.exp_le_exp.mpr ?_)
    rw [← eq, Nat.cast_mul]
    linarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) (f.k i))]

private lemma encode_over (j : Fin r) :
    ∀ᶠ E in stages p, ∀ i : s.ι, ∀ k a : Chair i, c.port k (c.node j a) ∈ stageImage E := by
  filter_upwards [eventually_map.mp c.port_over, eventually_map.mp c.node_over] with E g v i k a
  exact g _ (v ..)

variable {i : s.ι} {d : ℕ} {V : Type} [AddCommGroup V] [Module (QpBar p) V]

private abbrev screen (h k : Chair i) :=
  render (i := i) (if h = k then 1 else 0)
    (fun j : Fin r => (gear c).encode j i k)

private abbrev grid (k : Chair i) := visitGrid l (visits c k)

private lemma shift {k : Chair i} {x : Spot (Fin r) i → QpBar p}
    (band : x ∈ (grid c k).band d) (h : Chair i) :
    (fun a => screen c h k a * x a) ∈ (grid c h).band (s.K i + d) := by
  obtain ⟨g, hg, eq⟩ := band
  refine ⟨_, l.core.mul (c.port_mem k) hg, ?_⟩
  rintro (_ | ⟨j, a⟩)
  · simp only [screen, render, map_mul, Pi.mul_apply, visits, c.port_eval, eq]
    by_cases he : h = k
    · subst h
      simp
    simp [he, Ne.symm he]
  · simp only [screen, render, map_mul, eq]
    obtain ⟨_, over⟩ := (encode_over (s := s) c j).exists
    exact congrArg (· * _) (descend_eq (over ..))

private lemma switch {k : Chair i} {x : Spot (Fin r) i → V}
    (band : (grid c k).Band d x) (h : Chair i) :
    (grid c h).Band (s.K i + d) (fun a => screen c h k a • x a) := by
  induction band with
  | gen hg v =>
      simp_rw [smul_smul]
      exact .gen (shift c hg h) v
  | add _ _ ih ih' =>
      simp_rw [smul_add]
      exact .add ih ih'

private lemma decode {h : Chair i} {x : Spot (Fin r) i → V}
    (band : (grid c h).Band (n * s.K i) x) :
    x none = ∑ j : Fin r, ∑ a, (gear c).decode j i h a • x (some (j, a)) := by
  induction band with
  | @gen y hy v =>
      simp_rw [smul_smul, ← Finset.sum_smul]
      congr 1
      obtain ⟨g, hg, eq⟩ := hy
      obtain ⟨_, over⟩ := (eventually_map.mp c.decode_over).exists
      apply (algebraMap (QpBar p) (Cp p)).injective
      simp only [eq, map_sum, map_mul]
      refine (c.recover hg h).trans (Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun a _ => ?_)
      exact congrArg (· * _) (descend_eq (over h j a)).symm
  | add _ _ ih ih' =>
      simp only [smul_add, Finset.sum_add_distrib, ih, ih']

private lemma works (f : Frame s) {d m : ℕ} (hd : 0 < d) (hn : n = 1 + m * d) :
    ((gear c).spool d).Works f (H * f.m) m where
  encode j := sounds f _ (encode_over c j) (fun _ _ _ => c.port_bound ..)
  decode j := sounds f _ ((eventually_map.mp c.decode_over).mono fun _ h _ _ _ => h ..)
    (fun _ _ _ => c.decode_bound ..)
  mux := by
    intro V _ _ e x y leads
    filter_upwards [leads] with i hi h
    have b := Grid.Band.sum (s := Finset.univ) (fun k _ => switch c (hi k) h)
    have le : s.K i + e * (d * s.K i) ≤ (e + 1) * (d * s.K i) := by
      rw [add_mul, one_mul, add_comm]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hd) _
    convert b.mono le using 1
    funext a
    rcases a with _ | ⟨j, a⟩
    · simp [render, screen, ite_smul]
    · rfl
  recover := by
    intro V _ _ x y leads
    filter_upwards [leads] with i hi h k
    have le : s.K i + m * (d * s.K i) ≤ n * s.K i := by
      rw [hn, add_mul, one_mul, mul_assoc]
    have eq := decode c ((switch c (hi k) h).mono le)
    simp only [screen, render, ite_smul, one_smul, zero_smul, smul_smul] at eq
    exact eq

theorem spools (f : Frame s) {d : ℕ} (hd : 0 < d)
    {Q : Walk l s → Prop} (q : ∀ᶠ w in tight l s, Q w) :
    ∃ (rent : ℝ) (D : ℕ), ∀ m : ℕ, 0 < m →
      ∃ (w : Walk l s) (a : Setup w), Q w ∧ (a.spool d).Works f rent m ∧
        Fintype.card w.c.J ≤ D * m := by
  obtain ⟨ρ, hρ, k⟩ := q
  obtain ⟨H, B, _, packs⟩ := l.good.packet hρ
  refine ⟨H * f.m, B * (1 + d), fun m hm => ?_⟩
  obtain ⟨r, hr, _, ⟨c⟩⟩ := packs (1 + m * d) (by omega)
  refine ⟨walk c, gear c, k _ ?_, works c f hd rfl, ?_⟩
  · rintro i h (_ | ⟨j, a⟩)
    · exact c.center_sep h
    · exact c.node_sep j a
  · change Fintype.card (Fin r) ≤ _
    rw [Fintype.card_fin, mul_assoc, add_mul, one_mul, mul_comm d]
    exact hr.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm _))

end Spinning

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon
