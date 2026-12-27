module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Powered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.LowRank

/-!
Powered-gate tensor coherence calculus.

For slot `A` presented in register format `f : Reindex A (reg X)`,
a pattern `u` is a family of one-copy units on `X`. It specifies

* a basis change on `A`: centered, letterwise in this format;
* a `Gate` with this payload if ready (`Gate.HasPattern`);
* an action on Space (`PatternAct`; varying gate).

Transport pattern claims through:

* tensor, automatic `join` on format;
* slot permutation (changes domain of format);
* change one-copy alphabet (codomain; `reframe`).

Thus a tensor coherence problem reduces to the one-copy matrix equation
and a register format compatibility (often `rfl`). E.g. to prove two
outputs equal, write

```
  refine p1.unique ?_
  apply (p2.ten p3).reframe equiv
  · rfl
  · ... -- one copy
```

The Space input states must agree (possibly use `dance` separately).

Also `Pulse.gate` for controlled gates on (X-register, G-register)
and lemmas.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open H.Row _root_.Filter Filter

variable {A B : Slot} [Live A] [Live B]
variable {X Y G : Type} [Finite X] [Finite Y] [Finite G]
variable {e : Env}
variable {S : World}

namespace Gate

/-- Conjugate along a slot permutation. -/
@[expose] def rewire (s : Reindex A B) (g : Gate e A A) : Gate e B B :=
  ⟨g.change.reindex s, g.ready.reindex s⟩

theorem rewire_eq (s : Reindex A B) (g : Gate e A A) :
    g.rewire s = ((perm s.symm).trans g).trans (perm s) := rfl

@[simp] theorem rewire_change (s : Reindex A B) (g : Gate e A A) :
    (g.rewire s).change = g.change.reindex s := rfl

def HasPattern (f : Reindex A (e.reg X)) (u : ℕ → MatU X) (g : Gate e A A) : Prop :=
  g.change = (e.powered u).reindex f.symm

namespace HasPattern

variable {f : Reindex A (e.reg X)} {u : ℕ → MatU X} {g g' : Gate e A A}

theorem eq (p : g.HasPattern f u) :
    g.change = (e.powered u).reindex f.symm := p

theorem unique (p : g.HasPattern f u) (q : g'.HasPattern f u) : g = g' :=
  Gate.ext (congrArg BasisChange.mat (p.eq.trans q.eq.symm))

theorem one (f : Reindex A (e.reg X)) : (refl (e:=e) A).HasPattern f (fun _ => 1) := by
  simp [HasPattern]

theorem mul {v : ℕ → MatU X} (p : g.HasPattern f u) (q : g'.HasPattern f v) :
    (g'.trans g).HasPattern f (fun i => u i * v i) := by
  simp [HasPattern, p.eq, q.eq, Place.powered_mul, BasisChange.reindex_mul]

theorem inv (p : g.HasPattern f u) : g.symm.HasPattern f (fun i => (u i)⁻¹) := by
  simp [HasPattern, p.eq, Place.powered_inv, BasisChange.reindex_symm]

theorem kron [Nonempty X] [Nonempty Y] {h : Reindex B (e.reg Y)} {v : ℕ → MatU Y} {r : Gate e B B}
    (p : g.HasPattern f u) (q : r.HasPattern h v) :
    (g.kron r).HasPattern ((f.mul h).trans (Block.join e.lam X Y))
      (fun i => (u i).kron (v i)) := by
  rw [HasPattern, kron_change, p.eq, q.eq, Place.powered_kron,
    ← BasisChange.reindex_kron, ← BasisChange.reindex_trans]
  congr 1

theorem rewire (s : Reindex A B) (p : g.HasPattern f u) :
    (g.rewire s).HasPattern (s.symm.trans f) u := by
  rw [HasPattern, rewire_change, p.eq, ← BasisChange.reindex_trans]
  rfl

theorem reframe {h : Reindex A (e.reg Y)} {v : ℕ → MatU Y}
    (p : g.HasPattern f u) (s : X ≃ Y)
    (hh : f.trans (Block.letters e.lam s) = h)
    (hv : ∀ i, (u i).reindex s = v i) :
    g.HasPattern h v := by
  rw [HasPattern, ← funext hv, p.eq, Place.powered_reindex,
    ← BasisChange.reindex_trans, ← hh]
  congr 1
  funext i; ext; simp

theorem perm (σ : X ≃ X) (f : Reindex A (e.reg X)) :
    (Gate.perm (e:=e) ((f.trans (Block.letters e.lam σ)).trans f.symm)).HasPattern f
      (fun _ => MatU.perm σ) := by
  rw [HasPattern, perm_change, Place.powered_perm]
  ext; simp


theorem entry (p : g.HasPattern f u) (i a b) :
    g.mat i a b = ∏ j, (u i).center.mat (f i a j) (f i b j) := by
  simp [mat, p.eq, Place.powered_apply]

theorem unitary (p : g.HasPattern f u) (hu : ∀ i, (u i).Unitary) :
    g.change.Unitary := p.eq ▸ (e.powered_unitary hu).reindex f.symm

theorem norm_det [Nonempty X] (p : g.HasPattern f u) (i) [DecidableEq (A i)] :
    ‖(g.mat i).det‖ = 1 := by
  classical
  have hd : ‖(g.change.toMatU i).det‖ = 1 := by
    rw [p.eq, BasisChange.toMatU_reindex, MatU.det_reindex, MatU.det_eq]
    exact e.powered_norm_det u i
  rw [MatU.det_eq] at hd
  exact hd

theorem drift [Nonempty X] (p : g.HasPattern f u) : e.drift g.change = 0 := by
  classical
  have hj : e.jac g.mat = 0 := by
    funext
    simp [Place.jac, Matrix.rdet, Matrix.det_mul, p.norm_det]
  simp [Env.drift, show e.jac g.change.mat = 0 from hj]

end HasPattern

@[expose] def fromPattern [Nonempty X] (f : Reindex A (e.reg X)) (u : ℕ → MatU X)
    (h : ∃ c, ∀ i, (u i).Bound c) : Gate e A A :=
  ⟨_, h.elim fun _ hc => (Env.Ready.powered hc).reindex f.symm⟩

theorem hasPattern [Nonempty X] (f : Reindex A (e.reg X)) (u : ℕ → MatU X)
    (h : ∃ c, ∀ i, (u i).Bound c) :
    (fromPattern f u h).HasPattern f u := by rfl

end Gate

theorem Gate.HasPattern.val_act [Nonempty X]
    {f : Reindex A (e.reg X)} {u : ℕ → MatU X} {g : Gate e A A}
    (p : g.HasPattern f u) (x : Core e A) :
    (x.act g).val = x.val.act ((e.powered u).reindex f.symm) := by
  simp [Core.val_act, p.drift, ← p.eq]

namespace World

theorem Space.act_rewire_perm (s : Reindex A B) (g : ℕ → Gate S.e A A) (x : S.Space A) :
    (s ◂ₛ x).act (fun n => (g n).rewire s) = s ◂ₛ x.act g := by
  simp only [Gate.rewire_eq, Space.act_trans]
  rw [show (s ◂ₛ x).act (fun _ => .perm s.symm) = x from Space.perm_symm_perm ..]
  rfl

theorem Space.act_congr_mat {g h : ℕ → Gate S.e A B}
    (he : ∀ᶠ n in deep, ∀ᶠ i in S.e.u, (g n).mat i = (h n).mat i) (x : S.Space A) :
    x.act g = x.act h := by
  obtain ⟨w, a, ha⟩ := x.represented
  refine (ha.act h).uniq ((ha.act g).congr ?_) |>.symm
  refine he.mono fun n hn => congrArg Cloud.core (Cloud.act_eventuallyEq
    ((g n).kron (.refl _)).ready ((h n).kron (.refl _)).ready ?_)
  exact hn.mono fun i hi => by
    change ((g n).kron _).mat i = ((h n).kron _).mat i
    ext; simp [hi]

/-- `PatternAct f u x y`: the gate prescribed by `u` in format `f`
exists and sends `x` to `y`. -/
def PatternAct (f : Reindex A (S.e.reg X)) (u : ℕ → ℕ → MatU X) (x y : S.Space A) : Prop :=
  ∃ g, (∀ n, Gate.HasPattern f (u n) (g n)) ∧ x.act g = y

namespace PatternAct

variable {f : Reindex A (S.e.reg X)} {u v : ℕ → ℕ → MatU X} {x y z : S.Space A}

theorem ofGate (g : ℕ → Gate S.e A A) (p : ∀ n, (g n).HasPattern f (u n)) (x : S.Space A) :
    PatternAct f u x (x.act g) := ⟨g,p,rfl⟩

theorem one (f : Reindex A (S.e.reg X)) (x : S.Space A) :
    PatternAct f (fun _ _ => 1) x x :=
  ⟨_, fun _ => .one f, Space.act_refl x⟩

theorem id [Nonempty X] (x : S.Space (S.e.reg X)) :
    PatternAct (.refl _) (fun _ _ => (1 : MatU X)) x x := one _ _

theorem mul (p : PatternAct f u y z) (q : PatternAct f v x y) :
    PatternAct f (fun n i => u n i * v n i) x z := by
  obtain ⟨g,hg,rfl⟩ := p
  obtain ⟨h,hh,rfl⟩ := q
  exact ⟨_, fun n => (hg n).mul (hh n), Space.act_trans ..⟩

theorem inv (p : PatternAct f u x y) : PatternAct f (fun n i => (u n i)⁻¹) y x := by
  obtain ⟨g,h,rfl⟩ := p
  exact ⟨_, fun n => (h n).inv, Space.act_symm_act ..⟩

theorem unique (p : PatternAct f u x y) (q : PatternAct f u x z) : y = z := by
  obtain ⟨_,hg,rfl⟩ := p
  obtain ⟨_,hh,rfl⟩ := q
  rw [funext fun n => (hg n).unique (hh n)]

theorem unique_of_eventually (p : PatternAct f u x y) (q : PatternAct f v x z)
    (he : ∀ᶠ n in deep, ∀ᶠ i in S.e.u, u n i = v n i) : y = z := by
  obtain ⟨_,hg,rfl⟩ := p
  obtain ⟨_,hh,rfl⟩ := q
  refine Space.act_congr_mat (he.mono fun n hn => hn.mono fun i hi => ?_) _
  ext
  rw [(hg n).entry, (hh n).entry, hi]

theorem perm (s : Reindex A B) (p : PatternAct f u x y) :
    PatternAct (s.symm.trans f) u (s ◂ₛ x) (s ◂ₛ y) := by
  obtain ⟨_,h,rfl⟩ := p
  exact ⟨_, fun n => (h n).rewire s, Space.act_rewire_perm ..⟩

theorem ten [Nonempty X] [Nonempty Y] {h : Reindex B (S.e.reg Y)} {v} {a b}
    (p : PatternAct f u x y) (q : PatternAct h v a b) :
    PatternAct ((f.mul h).trans (Block.join S.e.lam X Y))
      (fun n i => (u n i).kron (v n i)) (x ⊗ₛ a) (y ⊗ₛ b) := by
  obtain ⟨_,hp,rfl⟩ := p
  obtain ⟨_,hq,rfl⟩ := q
  exact ⟨_, fun n => (hp n).kron (hq n), Space.act_kron ..⟩

theorem reframe {h : Reindex A (S.e.reg Y)} {v : ℕ → ℕ → MatU Y}
    (p : PatternAct f u x y) (s : X ≃ Y)
    (hh : f.trans (Block.letters S.e.lam s) = h)
    (hv : ∀ n i, (u n i).reindex s = v n i) :
    PatternAct h v x y := by
  obtain ⟨g,hg,rfl⟩ := p
  exact .ofGate g (fun n => (hg n).reframe s hh (hv n)) x

theorem reset {h : Reindex A (S.e.reg Y)} {v : ℕ → ℕ → MatU Y} {x' y' : S.Space A}
    (p : PatternAct f u x y) (s : X ≃ Y)
    (hx : x = x') (hy : y = y')
    (hh : f.trans (Block.letters S.e.lam s) = h)
    (hv : ∀ n i, (u n i).reindex s = v n i) :
    PatternAct h v x' y' :=
  hx ▸ hy ▸ p.reframe s hh hv

theorem permute (σ : X ≃ X) (f : Reindex A (S.e.reg X)) (x : S.Space A) :
    PatternAct f (fun _ _ => MatU.perm σ) x
      (((f.trans (Block.letters S.e.lam σ)).trans f.symm) ◂ₛ x) :=
  .ofGate _ (fun _ => .perm σ f) x

theorem edist_eq {a b} (p : PatternAct f u x y) (q : PatternAct f u a b) :
    edist y b = edist x a := by
  obtain ⟨_,hp,rfl⟩ := p
  obtain ⟨_,hq,rfl⟩ := q
  rw [funext fun n => (hp n).unique (hq n), Space.edist_act]



theorem scalar [Nonempty X] (f : Reindex A (S.e.reg X)) (x : S.Space A) (z : ℕ → ℕ → ℂˣ) :
    PatternAct f (fun n i => MatU.scalar X (z n i)) x x := by
  let g (n) : Gate S.e A A :=
    ⟨_, (Env.Ready.powered_scalar (z n)).reindex f.symm⟩
  refine ⟨g, fun _ => by rfl, ?_⟩
  obtain ⟨w,a,ha⟩ := x.represented
  refine (ha.act g).uniq (ha.congr (Eventually.of_forall fun n => ?_))
  let r (i) := expU (-Real.log ‖(z n i : ℂ)‖) * z n i
  let d (i) := ∏ _j : S.e.Copy i, r i
  have ps (i) : (g n).change.toMatU i = .scalar _ (d i) := by
    unfold g
    dsimp only
    rw [BasisChange.toMatU_reindex]
    suffices (S.e.powered (fun i => MatU.scalar X (z n i))).toMatU i = .scalar _ (d i) by
      rw [this, MatU.reindex_scalar]
    simp only [Place.powered_toMatU, MatU.center_scalar]
    exact MatU.pack_scalar (fun _ => r i)
  rw [Core.act, show ((g n).kron (.refl _)).change = .ofMatU (fun i => .scalar ((A*w.slot n) i) (d i)) by
      apply BasisChange.toMatU_injective
      funext i
      simp [ps]; rfl,
    Cloud.act_scalar, Cloud.core_val]
  simp [d, r, Complex.norm_exp, Real.exp_neg, Real.exp_log, norm_pos_iff]

end PatternAct
end World

namespace Pulse

variable [Nonempty X] [Nonempty G]
variable (p q : Pulse X G) (e : Env) (n : ℕ)

/-- A controlled gate on register (X,G). -/
def gate : Gate e (e.reg X * e.reg G) (e.reg X * e.reg G) :=
  .fromPattern (Block.join e.lam X G) (fun i => MatU.block (p n i))
    (p.bound.imp fun _ h i => MatU.Bound.block (h n i))

theorem pattern : (p.gate e n).HasPattern (Block.join e.lam X G) (fun i => MatU.block (p n i)) := by
  rfl

theorem patternAct (x : S.Space (S.e.reg X * S.e.reg G)) :
    World.PatternAct (Block.join S.e.lam X G) (fun m i => MatU.block (p m i))
      x (x.act (p.gate S.e)) :=
  .ofGate _ (p.pattern S.e) x

@[simp] theorem gate_one : (1 : Pulse X G).gate e n = .refl _ := by
  refine (pattern ..).unique ?_
  convert Gate.HasPattern.one (e:=e) (Block.join e.lam X G)
  rename_i i
  exact MatU.block_one

theorem gate_mul : (p*q).gate e n = (q.gate e n).trans (p.gate e n) := by
  refine (pattern ..).unique ?_
  convert (p.pattern e n).mul (q.pattern e n)
  rename_i i
  exact MatU.block_mul (p n i) (q n i)

theorem gate_inv : p⁻¹.gate e n = (p.gate e n).symm := by
  refine (pattern ..).unique ?_
  convert (p.pattern e n).inv
  rename_i i
  exact MatU.block_inv (p n i)

end Pulse
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
