module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Signed

/-!
# The deck cocycle for division brackets

Here we construct pair values on high-level points, checking
the cocycle and local constancy on those pairs given by certain
algebraic deck motions. This description will make Galois equivariance
direct from that of phase.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate

namespace BSD.P6.Spray

open BSD.Common Filter _root_.Topology Topology
open scoped BSD.Common.Analytic

open Esis Polar Edge Garden

namespace Shard

attribute [local instance] kiteFact

variable {p : Nat.Primes} {s : Stair p} {d₀ : Smoother s} (r : Shard d₀)
variable (j t : ℕ)

/-- A chosen deck motion over the single-section division cover. -/
@[ext] structure Move where
  roll : Label (s.D j)
  shift : Fin t → Tile (p.val ^ j)
  red : redLabel (s.base j) roll = 1
  keeps : display roll (r.P j) = r.P j

variable {r j t}

instance : Finite (r.Move j t) := by
  refine Finite.of_injective (fun u => (u.roll,u.shift)) ?_
  exact fun _ _ h => Move.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Shift in chart coordinates. -/
def Move.bump (u : r.Move j t) (m : Label (s.D j)) : Fin t → Tor :=
  fun i => spot (redLabel (s.power j) m) (u.shift i)

lemma Move.bump_order (u : r.Move j t) (m) : p.val^j • u.bump m = 0 :=
  funext fun _ => (exists_spot _ _).mp ⟨_,rfl⟩

lemma ratioEq (s : Stair p) (j) : s.D j = p.val^j * s.D 0 :=
  (s.gap (Nat.zero_le j)).trans (mul_comm ..)

variable [Tall (s.D j)]

/-- Algebraic deck motion. -/
def Move.run (u : r.Move j t) : vine (s.D j) t ⟶ vine (s.D j) t :=
  linear (fun i k => if k=i then 1 else 0) (fun i => thick (ratioEq s j) (u.shift i)) ≫
    deck u.roll t

variable (b : ℚ →+* ℂ)

lemma Move.run_ch (u : r.Move j t) (m) {z : ℂ} (hz : 0 < z.im) (x) :
    u.run.hom.app b (ch b m z x) =
      ch b (u.roll * m) z (x + u.bump m) := by
  rw [Move.run,QP.comp_hom,Sch.comp_app,linear_ch _ _ _ _ hz,deck_ch _ _ _ hz]
  apply congrArg
  funext i
  simp [ite_smul,spot_thick,bump]

private lemma rigid {m n : Label (s.D j)} {z : ℂ} (hz : 0 < z.im) {x y : Fin t → Tor}
    (he : redLabel (s.base j) m = redLabel (s.base j) n)
    (hc : ch b m z x = ch b n z y) :
    m = n ∧ x = y := by
  have e := congrArg ((foot _ _).hom.app b) hc
  rw [foot_ch _ _ hz,foot_ch _ _ hz] at e
  obtain ⟨γ,rfl,hγ⟩ := rootPt_trans b hz hz e
  rw [redLabel_tag] at he
  obtain rfl := Sector.free (s.large 0) hz hγ he.symm
  rw [tag_one] at hc ⊢
  exact ⟨rfl,inj_ch b m hz hc⟩

lemma Move.run_injective (a : (vine (s.D j) t).space.pt b) :
    Function.Injective (fun u : r.Move j t => u.run.hom.app b a) := by
  obtain ⟨m,z,x,hz,rfl⟩ := onto_ch b a
  intro u v h
  dsimp only at h
  rw [Move.run_ch b u m hz,Move.run_ch b v m hz] at h
  obtain ⟨e,d⟩ := rigid b hz (by rw [map_mul,map_mul,u.red,v.red]) h
  refine Move.ext (mul_right_cancel e) ?_
  funext i
  exact spot_injective _ (congrFun (add_left_cancel d) i)

variable (r)

/-- Two presentations at the same base parameter z are aligned. -/
structure Side (m : Label (s.D j)) (x : Fin t → Tor)
    (n : Label (s.D j)) (y : Fin t → Tor) : Prop where
  red : redLabel (s.base j) m = redLabel (s.base j) n
  same : display m (r.P j) = display n (r.P j)
  diff : p.val^j • x = p.val^j • y

section
omit [Tall (s.D j)]

variable {r} {m n m' : Label (s.D j)} {x y x' : Fin t → Tor}

lemma Side.symm (h : r.Side m x n y) : r.Side n y m x :=
  ⟨h.red.symm,h.same.symm,h.diff.symm⟩

lemma Side.trans (h : r.Side m x n y) (k : r.Side n y m' x') : r.Side m x m' x' :=
  ⟨h.red.trans k.red,h.same.trans k.same,h.diff.trans k.diff⟩

lemma Side.delta (h : r.Side m x n y) (i : Fin t) :
    ∃ d, y i - x i = mark (p.val^j) d := by
  simp_rw [eq_comm (a := y i - x i),exists_mark,smul_sub]
  exact sub_eq_zero.mpr (congrFun h.diff.symm i)

lemma Side.signed (h : r.Side m x n y) (σ : Signed t) :
    r.Side m (σ.on x) n (σ.on y) := by
  refine ⟨h.red,h.same,?_⟩
  rw [← map_nsmul,← map_nsmul,h.diff]

lemma Move.side (u : r.Move j t) (m) (x) :
    r.Side m x (u.roll * m) (x + u.bump m) := by
  constructor
  · rw [map_mul,u.red,one_mul]
  · rw [display_mul,u.keeps]
  · rw [smul_add,u.bump_order,add_zero]

lemma Side.move (h : r.Side m x n y) :
    ∃ u : r.Move j t, n = u.roll * m ∧ y = x + u.bump m := by
  have sh i : ∃ a, spot (redLabel (s.power j) m) a = y i - x i := by
    rw [exists_spot,smul_sub]
    exact sub_eq_zero.mpr (congrFun h.diff.symm i)
  choose shift hshift using sh
  let u : r.Move j t := {
    roll := n * m⁻¹
    shift := shift
    red := by rw [map_mul,map_inv,h.red,mul_inv_cancel]
    keeps := by rw [display_mul,← h.same,display_inv]
  }
  have e : u.bump m = y - x := funext hshift
  exact ⟨u, (inv_mul_cancel_right n m).symm, by rw [e]; abel⟩

instance : Nonempty (r.Move j t) :=
  ⟨⟨1,0,map_one _,display_one _⟩⟩

end

variable {b}

/-- Which move? Junk outside aligned pairs. -/
def which (a a' : (vine (s.D j) t).space.pt b) : r.Move j t :=
  Function.invFun (fun u => u.run.hom.app b a) a'

variable {r}

lemma which_move (u : r.Move j t) (a : (vine (s.D j) t).space.pt b) :
    r.which a (u.run.hom.app b a) = u :=
  Function.leftInverse_invFun (Move.run_injective b a) u

/-- The union of the graphs of the deck motions. -/
def Acts (r : Shard d₀) (a a' : (vine (s.D j) t).space.pt b) : Prop :=
  ∃ u : r.Move j t, a' = u.run.hom.app b a

variable {a a' a'' : (vine (s.D j) t).space.pt b} {z : ℂ}
variable {m n : Label (s.D j)} {x y : Fin t → Tor}

lemma Side.acts (h : r.Side m x n y) (b) (hz : 0 < z.im) :
    r.Acts (ch b m z x) (ch b n z y) := by
  obtain ⟨u,rfl,rfl⟩ := h.move
  exact ⟨u,(u.run_ch b m hz x).symm⟩

lemma Acts.side (h : r.Acts (ch b m z x) a) (hz : 0 < z.im) :
    ∃ n y, r.Side m x n y ∧ ch b n z y = a := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨_,_,u.side m x,(u.run_ch b m hz x).symm⟩

lemma Acts.locally (_h : r.Acts a a') :
    ∀ᶠ q in 𝓝 (a,a'), r.Acts q.1 q.2 → r.which q.1 q.2 = r.which a a' := by
  have := ((vine (s.D j) t).scene b).t2
  have e : ∀ᶠ q in 𝓝 (a,a'), ∀ u : r.Move j t,
      q.2 = u.run.hom.app b q.1 → a' = u.run.hom.app b a := by
    refine eventually_all.mpr fun u => ?_
    by_cases hu : a' = u.run.hom.app b a
    · exact Eventually.of_forall fun _ _ => hu
    · have hev : ∀ᶠ q in 𝓝 (a,a'), q.2 ≠ u.run.hom.app b q.1 :=
        (isClosed_eq continuous_snd
          ((u.run.hom.continuous_app b).comp continuous_fst)).isOpen_compl.mem_nhds hu
      exact hev.mono fun _ h k => (h k).elim
  filter_upwards [e] with q hq h
  obtain ⟨u,hu⟩ := h
  rw [hu, hq u hu, which_move, which_move]

variable (φ : (vine (s.D j) t).space.pt b → ZMod (p.val^j))

/-- The bracket reading on a pair, using the first member and
their motion. This description permits immediate Galois compatibility.
Here φ will be phase pulled up to the high space. -/
def score (r : Shard d₀) (i : Fin t) (a a' : (vine (s.D j) t).space.pt b) :
    ZMod (p.val^j) :=
  -(box (redTile (s.power j) (r.P j)) ((r.which a a').shift i) * φ a)

lemma score_equivariant (h : r.Acts a a') (i)
    (T : (vine (s.D j) t).space.pt b → (vine (s.D j) t).space.pt b)
    (ht : ∀ f : vine (s.D j) t ⟶ vine (s.D j) t,
      T (f.hom.app b a) = f.hom.app b (T a))
    (u : ZMod (p.val^j)) (hφ : φ (T a) = u * φ a) :
    r.score φ i (T a) (T a') = u * r.score φ i a a' := by
  obtain ⟨v,rfl⟩ := h
  rw [score,score,ht,which_move,which_move,hφ]
  ring

lemma score_locally (h : r.Acts a a') (hφ : IsLocallyConstant φ) (i) :
    ∀ᶠ q in 𝓝 (a,a'), r.Acts q.1 q.2 → r.score φ i q.1 q.2 = r.score φ i a a' := by
  have hnear : ∀ᶠ x in 𝓝 a, φ x = φ a := (hφ {φ a}).mem_nhds rfl
  filter_upwards [h.locally,continuousAt_fst.eventually hnear] with q hq he ha
  rw [score,score,hq ha,he]

variable (hφ : ∀ (m : Label (s.D j)) (z : ℂ), 0 < z.im → ∀ x,
  φ (ch b m z x) = (redLabel (s.power j) m).val.det)
include hφ

lemma Side.score (h : r.Side m x n y) (hz : 0 < z.im) (i) (d)
    (hd : y i - x i = mark (p.val^j) d) :
    r.score φ i (ch b m z x) (ch b n z y) =
      - box (redTile (s.power j) (display m (r.P j))) d := by
  obtain ⟨u,rfl,rfl⟩ := h.move
  rw [Pi.add_apply, add_sub_cancel_left] at hd
  obtain rfl : display (redLabel (s.power j) m) (u.shift i) = d := mark_injective _ hd
  rw [← u.run_ch b m hz, Shard.score, which_move, hφ _ _ hz,
    redTile_display,display_def,display_def,box_vecMul]

lemma score_cocycle (h : r.Acts a a') (h' : r.Acts a' a'') (i) :
    r.score φ i a a' + r.score φ i a' a'' = r.score φ i a a'' := by
  obtain ⟨m,z,x,hz,rfl⟩ := onto_ch b a
  obtain ⟨n,y,hy,rfl⟩ := h.side hz
  obtain ⟨_,w,hw,rfl⟩ := h'.side hz
  obtain ⟨d,hd⟩ := hy.delta i
  obtain ⟨e,he⟩ := hw.delta i
  have both : w i - x i = mark (p.val^j) (d+e) := by
    rw [map_add,← hd,← he]
    abel
  rw [hy.score φ hφ hz i d hd, hw.score φ hφ hz i e he,
    (hy.trans hw).score φ hφ hz i _ both, hy.same,box_add_right]
  abel

lemma score_signed (h : r.Side m x n y) (hz : 0 < z.im) (σ : Signed t) (i) :
    r.score φ i (ch b m z (σ.on x)) (ch b n z (σ.on y)) =
      (σ.sgn i : ℤ) • r.score φ (σ.perm i) (ch b m z x) (ch b n z y) := by
  obtain ⟨d,hd⟩ := h.delta (σ.perm i)
  have hd' : σ.on y i - σ.on x i = mark (p.val^j) ((σ.sgn i : ℤ) • d) := by
    rw [Signed.on_apply,Signed.on_apply,map_zsmul,← hd,smul_sub]
  rw [(h.signed σ).score φ hφ hz i _ hd', h.score φ hφ hz _ _ hd,
    ← Int.cast_smul_eq_zsmul (ZMod (p.val^j)), box_smul_right,zsmul_eq_mul,mul_neg]

end Shard

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
