module
public import OAI.NumberTheory.EllipticRank.SAM.Rise
public import OAI.NumberTheory.EllipticRank.SAM.Dawn

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
variable {c : Clock G} {I D : NSA.Obj.{0}} {P : ℝˢ} {ε K : G.R}

structure Short (c : Clock G) (I : NSA.Obj.{0}) : Prop where
  bits : ∃ n, Bits I n
  bound : (hcard I : ℝˢ) ≼ₐ[(c.q:ℝˢ)] 1

theorem Short.slim (s : Short c I) : Slim c I := (tiny_of_poly s.bits s.bound).slim
theorem Short.small (s : Short c I) : G.Small I := ⟨s.slim.finite,by trop only [s.bound]⟩

@[internal] def blank : D ⟶ᵢ Play I D := ★(fun d => (d,fun _ => 0))

theorem Level.first (ok : OK c P) (i : Short c I) (d : Short c D)
    (pos : 0 < ε) (low : 1 ≼ₐ[c.d] ε) :
    ∃ K, Nonempty (Level c V I D P ε K) := by
  obtain ⟨kn,km⟩ := headFactor_props ok i.bound pos low
  refine ⟨_,⟨⟨kn,km,⟨D,d.slim,blank⟩,⟨I,i.slim,seedRay c P⟩,
    _,ok.initial_room,ok.pose,?_⟩⟩⟩
  have := i.small; have := i.slim.ne; have := i.slim.finite
  have := d.small; have := d.slim.ne; have := d.slim.finite
  intro X Z r p h L _ F oak
  have e (j : D) : r.eval (blank j) = r.bare j := by
    unfold Rig.eval Rig.bare
    congr 1 <;> standardize <;> rfl
  simp only [Rig.mark,e]
  exact AlmostLE.of_le (dawn ok L oak.within pos)

theorem Beat.Stable.oak {u : Beat c V} {U : V.Sub} (h : u.Stable U) : u.Oak U.flag := by
  refine ⟨U.flag_within,?_⟩
  intro a t; rw [Sub.cut_flag]; split_ifs <;> simp [h a]

variable [c.Fast]

theorem Level.iter (l : Level c V I D P ε K) (ok : OK c P)
    (s : Supply c V) (n : ℕ) :
    Nonempty (Level c V I D P ε (factor c ^ n * K)) := by
  induction n with
  | zero => rw [pow_zero,one_mul]; exact ⟨l⟩
  | succ n ih => rw [pow_succ',mul_assoc]; exact ih.some.next ok s

omit [c.Fast] in
private theorem drop (kn : 0 ≤ K) (km : K ≼ₐ[c.d] 1)
    (ok : OK c P) (pos : 0 < ε) (low : 1 ≼ₐ[c.d] ε) :
    ∃ n : ℕ, factor c ^ n * K * G.res P ≤ ε := by
  obtain ⟨p,s,_,r⟩ := factor_props c
  obtain ⟨a,b⟩ := ok.res
  obtain ⟨n,g⟩ : K * G.res P ≼ₐ[(factor c)⁻¹] ε := by trop
  rw [abs_of_nonneg (mul_nonneg kn (by trop)), abs_of_pos pos] at g
  refine ⟨n,?_⟩
  rw [mul_assoc, ← le_inv_mul_iff₀ (pow_pos p _), ←inv_pow]
  rwa [abs_of_pos (inv_pos.mpr p),max_eq_right (by trop)] at g

/-- One-entry trials whose mean restricted rank achieves the target
density (up to allowed losses) on every invariant cut. -/
theorem phase (ok : OK c P) (i : Short c I) (d : Short c D)
    (s : Supply c V) (pos : 0 < ε) (low : 1 ≼ₐ[c.d] ε) :
    ∃ T : Draw c (Play I D),
    ∀ {X Z : C.Obj} (r : Rig I D c X Z) {p h}, r.Laser P p h → Embeds X V →
    ∀ U : X.Sub, r.u.Stable U →
      G.res p * U.dim - ravg (fun t => ((r.eval (T.read t)).image U).dim) ≤ₐ[c.d] h + ε := by
  have en : 0 < ε/2 := by trop
  have el : 1 ≼ₐ[c.d] (ε/2) := by trop
  obtain ⟨_,⟨l⟩⟩ := Level.first (V:=V) ok i d en el
  obtain ⟨n,g⟩ := drop l.nn l.mod ok en el
  obtain ⟨w⟩ := l.iter ok s n
  refine ⟨w.T,?_⟩
  intro X Z r p h L embed U stable
  have oak := stable.oak
  have b := w.bound r L embed oak
  simp only [Rig.mark,Sub.tr_flag,fill_marker] at b
  apply b.trans; apply AlmostLE.of_le
  exact (add_le_add le_rfl (((mul_le_mul_of_nonneg_left
    ((r.effort_le _ oak.within).trans L.dim_x) w.nn)).trans g)).trans
      (le_of_eq (by ring))

end OAI.NumberTheory.EllipticRank.SAM
