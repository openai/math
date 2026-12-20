module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Cast
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Pair
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StdOps

/-!
# Canonical single-packet projectors, independent of window
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet WallDom

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

private def flash {C : Sheet} (X : C.Ob) (U : C.Cut) (V : ℝ → C.Cut) : C.Arr :=
  have : Nonempty C.Arr := ⟨X.id⟩
  Classical.epsilon fun p => p.ProjOn X U ∧ ∃ a, p.ker = V a

private theorem flash_spec {C : Sheet} [C.Ab] {X : C.Ob} {U : C.Cut} {V : ℝ → C.Cut}
    (anti : Antitone V) (a) (dis : U ⊓ V a = ⊥) (sup : U ⊔ V a = X.full) :
    (flash X U V).ProjOn X U ∧ (flash X U V).ker = V a := by
  let p := X.project U (V a)
  have d := disjoint_iff.mpr dis
  have proj : p.ProjOn X U := Ob.projOn_project d sup
  have ker : p.ker = V a := Ob.ker_project d sup
  let q := flash X U V
  have spec : q.ProjOn X U ∧ ∃ b, q.ker = V b :=
    Classical.epsilon_spec (p := fun r : C.Arr => r.ProjOn X U ∧ ∃ b, r.ker = V b)
      ⟨p,proj,a,ker⟩
  obtain ⟨r,b,k⟩ := spec
  have e := r.im.trans proj.im.symm
  have eq : p = q := by
    rcases le_total a b with l | l
    · exact proj.uniq r.toProj e.le (by rw [ker,k]; exact anti l)
    · exact (r.uniq proj.toProj e.ge (by rw [ker,k]; exact anti l)).symm
  exact ⟨r, (congrArg Arr.ker eq.symm).trans ker⟩

namespace State

public def lights (d : State W P E) : Projections W E :=
  fun A B w v g b =>
    flash ((W.gv P (.slot B w)).ob (d.ob A)) (d.cut A B w v g b) (d.cut A B w v (other g))

variable {d : State W P E} {c : ℝ}
  {s : Finset ℕ} {A : HMat ℕ} {v : QRow ℕ}

public theorem Valid.shine (h : d.Valid c)
    (a : (rat s).Valid A) (r : PacketRow s v) (B w g b)
    (m) (span : A.PosDefOn s → A.span s v = m) :
    let X := (W.gv P (.slot B w)).ob (d.ob (offset s A))
    let p := d.lights (offset s A) B w v g b
    p.ProjOn X (d.cut (offset s A) B w v g b) ∧
    p.ker = d.cut (offset s A) B w v (other g) (m-b) := by
  intro X p
  let U := d.cut (offset s A) B w v
  have k := h.basic s
  by_cases pd : A.PosDefOn s
  · have f : IsFan ⊥ X.full m U := by
      rw [← span pd]
      exact (k.packet a pd r).fan B w
    have pos := f.pos
    have clip t := le_min (le_max_right t 0) pos.le
    have pair : FanPair X.full m U (U g b) (U (other g) (m-b)) := by
      rw [← f.clip g b, ← f.clip _ (m-b)]
      exact f.pair_two (other_ne g).symm (clip _) (clip _) (by grind)
    have both := f.compl pair
    exact flash_spec (f.anti _) _ both.inf both.sup
  · have z : X.full = ⊥ := (k.wall_slot B w).zero_of_not_posDef a pd
    have zero (j t) : U j t = ⊥ :=
      bot_unique ((show U j t ≤ X.full from k.le a r B w j t).trans z.le)
    exact flash_spec (X := X) (U := U g b) (V := U (other g))
      (fun _ _ _ => by simp [zero]) _ (by simp [zero]) (by simp [zero,z])

@[expose] public def Focus (d : State W P E) (A : HMat ℕ) (v : QRow ℕ) (m : ℝ) : Prop :=
  ∀ (B w g b),
    (d.lights A B w v g b).ProjOn
      ((W.gv P (.slot B w)).ob (d.ob A)) (d.cut A B w v g b) ∧
    (d.lights A B w v g b).ker = d.cut A B w v (other g) (m-b)

public theorem Valid.focus (h : d.Valid c)
    (a : (rat s).Valid A) (r : PacketRow s v)
    (m) (span : A.PosDefOn s → A.span s v = m) :
    d.Focus (offset s A) v m :=
  fun _ _ _ _ => h.shine a r _ _ _ _ m span

public theorem Focus.intertwine {A' v' m}
    (k : d.Focus A v m) (k' : d.Focus A' v' m)
    {f} (on : f :ₒ d.ob A ⟶ d.ob A') {B w}
    (keep : ∀ g b,
      ((W.gv P (.slot B w)).arr f).map (d.cut A B w v g b) ≤ d.cut A' B w v' g b)
    (g b) :
    (W.gv P (.slot B w)).arr f ⊚ d.lights A B w v g b =
      d.lights A' B w v' g b ⊚ (W.gv P (.slot B w)).arr f := by
  obtain ⟨p,e⟩ := k B w g b
  obtain ⟨q,l⟩ := k' B w g b
  rw [p.intertwine_iff q.toProj (Map.arr_on _ on), p.im, q.im, e, l]
  exact ⟨keep ..,keep ..⟩

end State
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
