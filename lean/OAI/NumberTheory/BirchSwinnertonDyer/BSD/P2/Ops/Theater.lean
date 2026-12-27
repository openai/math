module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Medium
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Ctx


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

variable {I K : Type} [Fintype I] [Fintype K] {z : Ribbon}

open _root_.CategoryTheory CategoryTheory SharedCat
variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C]
variable {m : Medium C}

/-- A context diagram represented in a medium (the box patches
must be cofinal). -/
structure Theater (z : Ribbon) (I K : Type) [Fintype I] [Fintype K] (m : Medium C) where
  space : Ctx z I K → m.Patch
  space_inf (x y) : space (x ⊓ y) = space x ⊓ space y
  size_space (x) : (space x).size = x.vol
  large (P) : ∃ B, P ≤ space (.box B)

namespace Theater

variable (t : Theater z I K m)


open Medium.Patch

lemma mono : Monotone t.space :=
  fun _ _ h => inf_eq_left.mp (by rw [← t.space_inf,inf_eq_left.mpr h])

lemma cover (x : m.M) : ∃ B, x ∈ t.space (.box B) := by
  obtain ⟨p,hp,hx⟩ := m.cover x
  obtain ⟨B,h⟩ := t.large ⟨_,⟨p,rfl⟩,p,hp,le_rfl⟩
  exact ⟨B,le_iff_mem.mp h hx⟩

lemma space_bot {x} {j} (h : (x j).width ≤ 0) : t.space x = ⊥ := by
  by_contra hn
  have hs := size_strictMono (bot_lt_iff_ne_bot.mpr hn)
  dsimp only at hs
  rw [size_bot,t.size_space,Ctx.vol,Ctx.volOn_pos] at hs
  exact (hs j (Finset.mem_univ j)).not_ge h

lemma separate {B H : Box (Coord I K)} {j} (h : (B j).snd ≤ (H j).fst) :
    t.space (.box B) ⊓ t.space (.box H) = ⊥ := by
  rw [← t.space_inf]
  apply t.space_bot (j := j)
  simp only [Pi.inf_apply,Ctx.box_apply,Extent.interval,Extent.bar_inf_bar,
    Extent.width_bar,sub_nonpos]
  exact (min_le_left ..).trans (h.trans (le_max_right ..))

def ShiftBox (a : m.Op) (H : Box (Coord I K)) : Prop :=
  ∀ B, ∀ ⦃x : m.M⦄, x ∈ t.space (.box B) → a x ∈ t.space (.box (B + H))

def Bounded (a : m.Op) : Prop := ∃ H, t.ShiftBox a H

def Shift (a : m.Op) (s : Ctx z I K) : Prop :=
  ∀ r, ∀ ⦃x : m.M⦄, x ∈ t.space r → a x ∈ t.space (r+s)


variable {t} {a b : m.Op} {H J : Box (Coord I K)} {s : Ctx z I K}

lemma Shift.box (h : t.Shift a s) (he : s ≤ .box H) : t.ShiftBox a H := by
  intro B x hx
  rw [Ctx.box_add]
  exact le_iff_mem.mp (t.mono (add_le_add le_rfl he)) (h _ hx)

lemma Shift.bounded (h : t.Shift a s) : t.Bounded a :=
  ⟨_,h.box s.le_box_cap⟩

lemma ShiftBox.mono (h : t.ShiftBox a H) (he : H ≤ J) : t.ShiftBox a J :=
  fun _ _ hx => le_iff_mem.mp (t.mono ((Ctx.box_le_box ..).mpr (add_le_add le_rfl he))) (h _ hx)

lemma Bounded.add (ha : t.Bounded a) (hb : t.Bounded b) : t.Bounded (a+b) := by
  obtain ⟨H,h⟩ := ha
  obtain ⟨J,g⟩ := hb
  exact ⟨H ⊔ J,fun _ _ hx => add_mem _ (h.mono le_sup_left _ hx) (g.mono le_sup_right _ hx)⟩

lemma Bounded.mul (ha : t.Bounded a) (hb : t.Bounded b) : t.Bounded (a*b) := by
  obtain ⟨H,h⟩ := ha
  obtain ⟨J,g⟩ := hb
  refine ⟨J+H, fun _ _ hx => ?_⟩
  rw [← add_assoc]
  exact h _ (g _ hx)

lemma Bounded.controlled (ha : t.Bounded a) : m.Controlled a := by
  obtain ⟨H,h⟩ := ha
  intro P
  obtain ⟨B,hB⟩ := t.large P
  exact ⟨_, fun _ hx => h B (le_iff_mem.mp hB hx)⟩


lemma bounded_algebraMap [Linear ℚ C] (q : ℚ) : t.Bounded (algebraMap ℚ m.Op q) := by
  refine ⟨0,fun _ _ hx => ?_⟩
  rw [add_zero, Medium.algebraMap_apply]
  exact qsmul_mem _ _ hx

variable (t)

private def Crew (S : Set m.Op) : Prop :=
  ∀ x ∈ S, t.Bounded x ∧ ∀ y ∈ S, Commute x y

private lemma crew_extend (F) (h : t.Crew F) :
    ∃ S : Set m.Op, F ⊆ S ∧ t.Crew S ∧
      ∀ a, t.Bounded a → (∀ y ∈ S, Commute a y) → a ∈ S := by
  have hull : ∃ S, F ⊆ S ∧ Maximal t.Crew S := by
    apply zorn_subset_nonempty { S | t.Crew S } _ F h
    intro c hc hch _
    refine ⟨⋃₀ c, ?_, fun _ hg => Set.subset_sUnion_of_mem hg⟩
    rintro a ⟨R,hR,ha⟩
    refine ⟨((show t.Crew R from hc hR) _ ha).1, ?_⟩
    rintro b ⟨U,hU,hb⟩
    rcases hch.total hR hU with hl | hl
    · exact ((show t.Crew U from hc hU) _ (hl ha)).2 _ hb
    · exact ((show t.Crew R from hc hR) _ ha).2 _ (hl hb)
  obtain ⟨S,hf,hs,hm⟩ := hull
  refine ⟨S,hf,hs,fun a ha hc => ?_⟩
  have hi : t.Crew (insert a S) := by
    rintro x (rfl|hx)
    · refine ⟨ha,?_⟩
      rintro y (rfl|hy)
      · exact Commute.refl _
      · exact hc _ hy

    · refine ⟨(hs _ hx).1,?_⟩
      rintro y (rfl|hy)
      · exact (hc _ hx).symm
      · exact (hs _ hx).2 _ hy
  exact hm hi (Set.subset_insert ..) (Set.mem_insert _ _)

end Theater

/-- Also choose a maximal commutative algebra of bounded operators. -/
structure Company (z : Ribbon) (I K : Type) [Fintype I] [Fintype K] (m : Medium C)
    extends Theater z I K m where
  A : Type
  [comm : CommRing A]
  [alg : Algebra ℚ A]
  act : A →ₐ[ℚ] m.Op
  inj : Function.Injective act
  bounded (a) : toTheater.Bounded (act a)
  maximal (f) (h : toTheater.Bounded f) (c : ∀ a, Commute f (act a)) : ∃ a, act a = f

attribute [instance] Company.comm Company.alg


lemma Theater.maximal [Linear ℚ C] (t : Theater z I K m) (F : Set m.Op)
    (hb : ∀ f ∈ F, t.Bounded f)
    (hc : ∀ f ∈ F, ∀ g ∈ F, Commute f g) :
    ∃ c : Company z I K m, c.toTheater = t ∧ ∀ f ∈ F, ∃ a, c.act a = f := by
  obtain ⟨S,hF,hs,hm⟩ := t.crew_extend F (fun f hf => ⟨hb f hf, hc f hf⟩)
  have scalar (q : ℚ) : algebraMap ℚ m.Op q ∈ S :=
    hm _ (bounded_algebraMap _) (fun _ _ => Algebra.commutes _ _)
  let A : Subalgebra ℚ m.Op :=
    { carrier := S
      algebraMap_mem' := scalar
      zero_mem' := by simpa using scalar 0
      one_mem' := by simpa using scalar 1
      add_mem' := fun ha hb => hm _ ((hs _ ha).1.add (hs _ hb).1)
        fun _ hx => ((hs _ ha).2 _ hx).add_left ((hs _ hb).2 _ hx)
      mul_mem' := fun ha hb => hm _ ((hs _ ha).1.mul (hs _ hb).1)
        fun _ hx => ((hs _ ha).2 _ hx).mul_left ((hs _ hb).2 _ hx) }
  let c : Company z I K m :=
    { toTheater := t
      A := A
      comm := { mul_comm := fun a b => Subtype.ext ((hs _ a.property).2 _ b.property).eq }
      act := A.val
      inj := Subtype.val_injective
      bounded := fun a => (hs _ a.property).1
      maximal := fun f h c => ⟨⟨f, hm _ h fun x hx => c ⟨x,hx⟩⟩,rfl⟩ }
  exact ⟨c,rfl,fun f hf => ⟨⟨f,hF hf⟩,rfl⟩⟩

namespace Company

variable (c : Company z I K m)
open Medium.Patch

def board : Board (d:=Coord I K) Finset.univ c.A m.Patch where
  toGauge := m.gauge c.act.toRingHom (fun a => (c.bounded a).controlled)
  density := 1
  density_nonneg := zero_le_one
  W B := c.space (.box B)
  W_compare h := c.mono ((Ctx.box_le_box ..).mpr fun j => h j (Finset.mem_univ _))
  fin_W _ := trivial
  size_W B := (c.size_space _).trans (by rw [Ctx.vol_box,one_mul]; rfl)
  W_separate _ h := c.separate h

lemma board_W (B) : c.board.W B = c.space (.box B) := rfl
lemma board_density : c.board.density = 1 := rfl
lemma board_size (P) : c.board.size P = P.size := rfl
lemma board_fin (P) : c.board.fin P := trivial

lemma mem_push (a P x) : x ∈ c.board.push a P ↔ ∃ y ∈ P, c.act a y = x := m.mem_push ..

lemma push_le (a P Q) :
    c.board.push a P ≤ Q ↔ ∀ ⦃x : m.M⦄, x ∈ P → c.act a x ∈ Q := by
  rw [le_iff_mem]
  simp only [mem_push]
  exact ⟨fun h _ hx => h ⟨_,hx,rfl⟩, by rintro h _ ⟨_,hy,rfl⟩; exact h hy⟩

lemma bounds_iff (a H) : c.board.Bounds a H ↔ c.ShiftBox (c.act a) H :=
  forall_congr' fun _ => c.push_le ..

lemma bounded_board (a) : ∃ H, c.board.Bounds a H :=
  let ⟨H,h⟩ := c.bounded a
  ⟨H,(c.bounds_iff ..).mpr h⟩


/-- Context shift by `s`. -/
def Fits (a : c.A) (s : Ctx z I K) : Prop :=
  ∀ r, c.board.push a (c.space r) ≤ c.space (r+s)

/-- Injective admissible operator. -/
def Pure (a : c.A) : Prop := Function.Injective (c.act a)

variable {c} {a b : c.A} {s : Ctx z I K}

lemma pure_one : c.Pure 1 := by
  unfold Pure
  rw [map_one]; exact fun _ _ => id

lemma Pure.mul (ha : c.Pure a) (hb : c.Pure b) : c.Pure (a*b) := by
  unfold Pure at *
  rw [map_mul]; exact ha.comp hb

lemma Pure.cancel {x y} (ha : c.Pure a) (h : a * x = a * y) : x = y := by
  apply c.inj
  have he := congrArg c.act h
  rw [map_mul,map_mul] at he
  exact LinearMap.ext fun v => ha (DFunLike.congr_fun he v)

lemma Pure.size_push (ha : c.Pure a) (P) : (c.board.push a P).size = P.size :=
  let h := (c.bounded a).controlled.image_size P
  le_antisymm h.1 (h.2 ha)

lemma Pure.le_of_push_le {P Q} (ha : c.Pure a) (h : c.board.push a P ≤ c.board.push a Q) :
    P ≤ Q := by
  rw [push_le] at h
  refine le_iff_mem.mpr (fun x hx => ?_)
  obtain ⟨y,hy,hyx⟩ := (c.mem_push ..).mp (h hx)
  exact ha hyx ▸ hy

lemma Fits.bounds {H} (h : c.Fits a s) (hs : s ≤ .box H) :
    c.board.Bounds a H :=
  fun _ => (h _).trans (by rw [board_W,Ctx.box_add]; exact c.mono (add_le_add le_rfl hs))


lemma fits_one : c.Fits 1 0 := fun r => by simp

lemma Fits.mul {u} (ha : c.Fits a s) (hb : c.Fits b u) : c.Fits (a*b) (s+u) := by
  intro r
  rw [c.board.push_mul,add_comm s,← add_assoc]
  exact (c.board.push_mono _ (hb r)).trans (ha _)

lemma Pure.shift_space (ha : c.Pure a) (h : c.Fits a s) (hs : s.Flat) (r) :
    c.board.push a (c.space r) = c.space (r+s) := by
  refine c.board.eq_of_size (h _) (c.board_fin _) ?_
  rw [board_size,board_size,ha.size_push,c.size_space,c.size_space]
  exact (hs.volOn_add _ _).le

lemma Pure.divide {H} (ha : c.Pure a)
    (h : ∀ B, c.board.push b (c.board.W B) ≤ c.board.push a (c.board.W (B+H))) :
    ∃ d, c.board.Bounds d H ∧ a*d = b := by
  have local_lift (B) {x} (hx : x ∈ c.board.W B) :=
    (c.mem_push ..).mp ((c.push_le ..).mp (h B) hx)
  have global_lift (x) : ∃ y, c.act a y = c.act b x := by
    obtain ⟨B,hx⟩ := c.cover x
    obtain ⟨y,_,e⟩ := local_lift B hx
    exact ⟨y,e⟩
  choose v hv using global_lift
  let g : m.Op :=
    { toFun := v
      map_add' := fun _ _ => ha (by simp [hv])
      map_smul' := fun _ _ => ha (by simp [hv]) }
  have step (x) : c.act a (g x) = c.act b x := hv x

  have hg : c.ShiftBox g H := by
    intro B x hx
    obtain ⟨y,hy,e⟩ := local_lift B hx
    rwa [ha ((step x).trans e.symm)]
  have comm (p q : c.A) x : c.act p (c.act q x) = c.act q (c.act p x) :=
    DFunLike.congr_fun ((Commute.all p q).map c.act).eq x
  have cg (p : c.A) : Commute g (c.act p) := by
    refine LinearMap.ext fun x => ha ?_
    change c.act a (g (c.act p x)) = c.act a (c.act p (g x))
    rw [step,comm b p,comm a p,step]
  obtain ⟨d,hd⟩ := c.maximal g ⟨_,hg⟩ cg
  refine ⟨d, (c.bounds_iff ..).mpr (hd.symm ▸ hg), c.inj ?_⟩
  rw [map_mul,hd]; exact LinearMap.ext step

lemma Pure.unit (ha : c.Pure a) (h : c.Fits a s) (hs : s.Flat) : IsUnit a := by
  obtain ⟨d,_,hd⟩ := ha.divide (b := 1) (H := (-s).cap) (by
    intro B
    rw [c.board.push_one, board_W, board_W, ha.shift_space h hs, Ctx.box_add, add_assoc]
    exact c.mono (le_add_of_nonneg_right (by simpa using add_le_add (-s).le_box_cap (le_refl s))))
  exact ⟨⟨a,d,hd,(mul_comm ..).trans hd⟩,rfl⟩

lemma pure_unit (h : IsUnit a) : c.Pure a := by
  obtain ⟨u,rfl⟩ := h
  intro x y e
  have hu : c.act ↑u⁻¹ * c.act u = 1 := by simp [← map_mul]
  exact (DFunLike.congr_fun hu x).symm.trans ((congrArg (c.act ↑u⁻¹) e).trans (DFunLike.congr_fun hu y))


lemma Fits.inv {u : c.Aˣ} (h : c.Fits u s) (hs : s.Flat) :
    c.Fits ↑u⁻¹ (-s) := by
  intro r
  apply (c.board.push_le_push_iff u.isUnit).mp
  rw [← c.board.push_mul,(pure_unit u.isUnit).shift_space h hs]; simp

end Company

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
