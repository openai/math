module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Air
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Press

/-!
# Fresh-axis broadcast

It suffices to seed each reference axis in a two-axis window (the same
auxiliary coefficient prime for both). By the horizontal network this
delivers there, hence on one axis by support descent, hence with arbitrary
represented spectators. Thus we may use a fresh axis and land at the
desired target.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 WX SharedCat


variable {C : Context} {W : WX C}

def Slim (W : WX C) :=
  ∀ k, W.support k ⊆ C.model.spread (Set.range (W.k k))

/-- Minimal-support limb. -/
abbrev trim (W : WX C) {I : Type} [Fintype I] [LinearOrder I]
    (e : I ↪ W.I) : W.Limb where
  I := I
  B k := C.model.block (e.trans (W.k k))
  allows k := C.model.allows_block (fun _ => (W.allows k).mem _)
  e := e
  sub k := ⟨C.model.spread_subset_iff.mpr (by rintro _ ⟨_,rfl⟩; exact (W.allows k).pool _),fun _ => rfl⟩

theorem trim_slim (W : WX C) {I : Type} [Fintype I] [LinearOrder I]
    (e : I ↪ W.I) : Slim (trim W e).wx := fun _ => .rfl

private lemma names (k : W.α) :
    ∃ x y : C.model.axes,
      (x : ℝ) ∉ Set.range (W.k k) ∧ (y : ℝ) ∉ Set.range (W.k k) ∧ (x : ℝ) ≠ (y : ℝ) := by
  have h := C.model.infinite_axes.sdiff (Set.finite_range (W.k k))
  obtain ⟨x,hx,y,hy,n⟩ := h.nontrivial
  exact ⟨⟨x,hx.1⟩,⟨y,hy.1⟩,hx.2,hy.2,n⟩


abbrev fresh (l : Slim W) (x : W.α → C.model.axes)
    (h : ∀ k, (x k : ℝ) ∉ Set.range (W.k k)) : W.Along where
  loc := x
  disjoint k := by
    apply Disjoint.mono_left (l k)
    rw [← C.model.spread_singleton]
    exact C.model.spread_disjoint (W.allows k).range_subset
      (Set.singleton_subset_iff.mpr (x k).2) (by simpa using h k)

lemma fresh_slim (l : Slim W) (x : W.α → C.model.axes)
    (h : ∀ k, (x k : ℝ) ∉ Set.range (W.k k)) :
    Slim (fresh l x h).right.wx :=
  fun k => C.model.pool_subset_spread (show (x k : ℝ) ∈ _ from ⟨(),rfl⟩)

lemma split (l : Slim W) :
    ∃ a b : W.Along, Slim a.right.wx ∧ Slim b.right.wx ∧
      ∀ k, a.both.support k ∩ b.both.support k ⊆ W.support k := by
  choose x y hx hy n using (names (W := W))
  refine ⟨fresh l x hx,fresh l y hy,fresh_slim _ _ _,fresh_slim _ _ _,fun k z m => ?_⟩
  rcases m.1 with u|u
  · exact u
  rcases m.2 with v|v
  · exact v
  exact (Set.disjoint_left.mp (C.model.pool_disjoint (x k).2 (y k).2 (n k)) u v).elim

abbrev evening (W : WX C) : W.T := LegTwist.base W.ref


lemma evening_spare (j : W.I) : Spare j (evening W) :=
  ⟨by simp [evening],fun k => by
    simp only [evening,LegTwist.twist_base,Twist.width_base]
    exact C.R.width_ref⟩

lemma limb_spare (L : W.Limb) {j} (n : j ∉ Set.range L.e) (t : L.wx.T) :
    Spare j (L.step.tm t) := by
  change Spare j (LegTwist.inflate _ _ t)
  constructor
  · rw [LegTwist.leg_inflate]
    exact Function.extend_apply' _ _ _ n
  · intro k
    rw [LegTwist.twist_inflate,Twist.width_inflate_outside _ _ _ n]
    exact C.R.width_ref

variable [Subsingleton W.α]
namespace Msg

variable (m : Msg) (i : W.I) (s : Cut ℝ) (c : ℝ)


private lemma board_empty [IsEmpty W.I] (t : W.T) : Nonempty (Addr (board t)) :=
  addr_exists (((W.loose_ord (.clear _)).soundG_of_length
    (x := ((wire W).tray 1).box t) ((wire W).hard 1).valid
    ⟨[],0,.nil⟩ (by change 0 = _; simp)).repr)

lemma board_evening : Nonempty (Addr (board (evening W))) := by
  let L := trim W (Function.Embedding.ofIsEmpty (α := Fin 0))
  obtain ⟨r⟩ := board_empty (evening L.wx)
  rewrite [evening,← L.step.tm_base]
  exact ⟨r.relay L.step (wire_step _)⟩

lemma ready_single [Subsingleton W.I] : m.Ready i s (evening W) c := by
  have : Nonempty W.I := ⟨i⟩
  exact ⟨board_evening,addr_exists (((W.loose_ord (.clear _)).soundG_of_length
    (x := ((m.line i s).tray (m.word i c)).box (evening W))
    ((m.line i s).hard _).valid (m.forest W i s)
    (by change 1 = _; exact Nat.card_unique.symm)).repr)⟩

lemma ready_evening : m.Ready i s (evening W) c := by
  let L := trim W (I := Unit) ⟨fun _ => i,fun _ _ _ => rfl⟩
  rewrite [evening,← L.step.tm_base]
  exact (ready_single m (() : L.wx.I) s c).up L.step


variable {m i s c} {h : Cut ℝ} {d r v : ℕ}

lemma thin_if_fresh (l : Slim W) (t) (r : m.Ready i s t c) (k : m.Loaded s c d)
    (h : ∀ a : W.Along, Slim a.right.wx → m.Thin (a.left.e i) s (a.left.step.tm t) c d v) :
    m.Thin i s t c d v := by
  obtain ⟨a,b,u,v,x⟩ := split l
  exact thin_down a.left.step k b.left.step (h a u) (h b v) (fun j => ⟨j,j,x j⟩) r

/-- Two-axis reference hum. -/
def Score (C : Context) (m : Msg) (h : Cut ℝ) (d : ℕ) :=
  ∃ q, ∀ {W : WX C} [Subsingleton W.α] [Nonempty W.α] {i j : W.I},
    i ≠ j → (∀ z, z = i ∨ z = j) → m.Hum i h (evening W) 0 d q

variable [Nonempty W.α] (n : Network m h C.R.b) (p : n.Armed d)
include p

lemma Score.pair (b : Score C m h d) {j : W.I} (ne : i ≠ j)
    (pair : ∀ z, z = i ∨ z = j) : m.Play i h (evening W) 0 d :=
  let ⟨_,b⟩ := b
  concert (Classical.arbitrary _) n p ne (evening_spare _) (evening_spare _)
    (b ne pair) (b ne.symm (fun z => (pair z).symm))


lemma Score.single [Subsingleton W.I] (b : Score C m h d) (l : Slim W) :
    m.Play i h (evening W) 0 d := by
  rw [← thin_one]
  refine thin_if_fresh l _ (ready_evening ..) (p none).out (fun a _ => ?_)
  rewrite [evening,a.left.step.tm_base]
  rw [thin_one]
  refine b.pair n p (a.ne_top i) ?_
  rintro (_|z)
  · exact .inr rfl
  · exact .inl (congrArg _ (Subsingleton.elim z i))

lemma Score.slim (b : Score C m h d) (l : Slim W)
    (g : Cable m h s c) (mass : C.R.b < g.E.val.nu)
    (k : g.Armed (v*d)) (dvd : m.fare s c g.z ∣ r)
    (t : W.T) (e : m.Ready i s t c) (u : m.Ready i s t g.z) :
    m.Thin i s t c (r*(v*d)) v := by
  refine thin_if_fresh l _ e (k.arrived.mul r) (fun a x => ?_)
  let j : a.right.wx.I := ()
  refine g.land (a.ne_top i) k (limb_spare a.left (by rintro ⟨z,h⟩; exact a.ne_top z h) t)
    mass (repr_of_addr (u.up a.left.step).port) dvd ?_
  have y := b.single n p (i := j) x
  have z : a.right.joinMap a.left (evening a.right.wx) t = a.left.step.tm t :=
    congrArg (· t) (a.right.joinMap_left_base a.left)
  rewrite [← z]
  exact (y.mix a.apart.symm (p none).out (ready_evening ..) (repr_of_addr e.board)).thin (p none).out v

open Filter

omit p [Nonempty W.α] in
lemma ready_high (m : Msg) (i : W.I) (s : Cut ℝ) (c : ℝ) :
    ∀ᶠ t in W.dial.rays.high, m.Ready i s t c := by
  filter_upwards [((wire W).scan 1).pm.repr_high,
    ((m.line i s).scan (m.word i c)).pm.repr_high] with t h k
  exact ⟨addr_exists h,addr_exists k⟩

lemma Score.high (b : Score C m h d)
    (g : Cable m h s c) (mass : C.R.b < g.E.val.nu)
    (k : g.Armed (v*d)) (dvd : m.fare s c g.z ∣ r) :
    ∀ᶠ t in W.dial.rays.high, m.Thin i s t c (r*(v*d)) v := by
  let L := trim W (.refl _)
  let j : L.wx.I := i
  have le (z) : ∀ᶠ t in W.dial.rays.high, m.Ready j s t z := ready_high m j s z
  filter_upwards [le c,le g.z] with t e u
  have y := (b.slim n p (trim_slim W (.refl _)) g mass k dvd t e u).up L.step (k.arrived.mul r) e
  rw [show L.step.tm = TMap.id L.wx.T from Step.refl_tm (W := W)] at y
  exact y

end Msg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
