module

public import OAI.NumberTheory.BSD.C07.Fridge.Jar
public import OAI.NumberTheory.BSD.C03.Transport.Link
public import OAI.NumberTheory.BSD.C03.Strong.Tens
public import OAI.NumberTheory.BSD.C03.Strong.Defs
public import OAI.NumberTheory.BSD.C04.BDiag.Tensor
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.C03.Strong.Sat
import OAI.NumberTheory.BSD.Cat.Ultra.CutTens
import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-!
# Limits for the refrigerator

## Double links

Small cospan calculus. We want to transport a diagram of bundles
(most importantly, the square of isos, along with intertwining conditions)
through both the limit step and a trim step.

Use pairs of links to a common apex bundle to transfer in one shot:
we can express preservation of equations without having the whole diagram
of interest at the apex of the cospan.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07

open ShaFiniteness Stage Obj AC Filter

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {B C : AC} [∀ i, (A i).Tensor] [B.Tensor] [C.Tensor]
variable (P : Transport u A B) (F : C.Strong B)

/-- Signed pair of links between bundles. -/
structure Bridge (X : ∀ i, (A i).Bundle) (x : C.Bundle) where
  apex : B.Bundle
  push : P.Link X apex
  pull : F.Link x apex

namespace Bridge

variable {P F}
variable {X Y Z W : ∀ i, (A i).Bundle} {x y z w : C.Bundle}
variable (l : Bridge P F X x) (m : Bridge P F Y y) (n : Bridge P F Z z)

def Rel (f : ∀ i, X i ⟶ᵦ Y i) (f' : x ⟶ᵦ y) : Prop :=
  ∃ b, l.push.relHom m.push f b ∧ l.pull.relHom m.pull f' b

def RelCut (U : ∀ i, (X i).Cut) (U' : x.Cut) : Prop :=
  ∃ b, l.push.fiber.relCut U b ∧ l.pull.fiber.relCut U' b

@[implicit_reducible]
def tens : Bridge P F (fun i => X i ⊗ᵦ Y i) (x ⊗ᵦ y) :=
  ⟨_, l.push.tens m.push, l.pull.tens m.pull⟩

theorem rel_id : l.Rel l (fun i => (X i).id) x.id :=
  ⟨_, l.push.rel_id, l.pull.rel_id⟩

theorem rel_top : l.RelCut (fun _ => ⊤) ⊤ :=
  ⟨_, l.push.fiber.rel_top, l.pull.fiber.rel_top⟩

theorem rel_assoc :
    ((l.tens m).tens n).Rel (l.tens (m.tens n))
      (fun i => ((X i).assoc (Y i) (Z i)).hom) (x.assoc y z).hom :=
  ⟨(l.apex.assoc ..).hom, l.push.obj.rel_assoc m.push.obj n.push.obj,
    (l.pull.rel_assoc m.pull n.pull).hom⟩

theorem rel_braid :
    (l.tens m).Rel (m.tens l)
      (fun i => ((X i).braid (Y i)).hom) (x.braid y).hom :=
  ⟨(l.apex.braid ..).hom, l.push.obj.rel_braid m.push.obj, (l.pull.rel_braid m.pull).hom⟩

variable {l m n}
variable {f : ∀ i, X i ⟶ᵦ Y i} {f' : x ⟶ᵦ y}
variable {U : ∀ i, (X i).Cut} {U' : x.Cut} {V : ∀ i, (Y i).Cut} {V' : y.Cut}

/-- Transport equality of arrows. -/
theorem Rel.eq {g : ∀ i, X i ⟶ᵦ Y i} {g' : x ⟶ᵦ y}
    (h : l.Rel m f f') (k : l.Rel m g g') (e : ∀ᶠ i in u, f i = g i) :
    f' = g' := by
  obtain ⟨a, h₁, h₂⟩ := h
  obtain ⟨b, k₁, k₂⟩ := k
  obtain rfl : a = b := (h₁.congr' e).unique k₁
  exact Bundle.Hom.ext_fiber (l.pull.fiber.injective_map m.pull.fiber
    (h₂.fiber.eq.trans k₂.fiber.eq.symm))

theorem Rel.comp {g : ∀ i, Y i ⟶ᵦ Z i} {g' : y ⟶ᵦ z}
    (k : m.Rel n g g') (h : l.Rel m f f') : l.Rel n (fun i => g i ∘ᵦ f i) (g' ∘ᵦ f') := by
  obtain ⟨_, h₁, h₂⟩ := h
  obtain ⟨_, k₁, k₂⟩ := k
  exact ⟨_, k₁.comp h₁, k₂.comp h₂⟩

theorem Rel.tens {r : Bridge P F W w} {g : ∀ i, Z i ⟶ᵦ W i} {g' : z ⟶ᵦ w}
    (h : l.Rel m f f') (k : n.Rel r g g') :
    (l.tens n).Rel (m.tens r) (fun i => f i ⊗ₕᵦ g i) (f' ⊗ₕᵦ g') := by
  obtain ⟨a, h₁, h₂⟩ := h
  obtain ⟨b, k₁, k₂⟩ := k
  exact ⟨a ⊗ₕᵦ b, h₁.obj.tens k₁.obj, h₂.obj.tens k₂.obj⟩

theorem RelCut.eq {V : ∀ i, (X i).Cut} {V' : x.Cut}
    (h : l.RelCut U U') (k : l.RelCut V V') (e : ∀ᶠ i in u, U i = V i) :
    U' = V' := by
  obtain ⟨a, h₁, h₂⟩ := h
  obtain ⟨b, k₁, k₂⟩ := k
  exact l.pull.fiber.injective_cut
    (h₂.eq.trans ((P.limit.eq h₁ k₁ e).trans k₂.eq.symm))

theorem RelCut.tens (h : l.RelCut U U') (k : m.RelCut V V') :
    (l.tens m).RelCut (fun i => U i ⊗ₛ V i) (U' ⊗ₛ V') := by
  obtain ⟨_, h₁, h₂⟩ := h
  obtain ⟨_, k₁, k₂⟩ := k
  exact ⟨_, h₁.tens k₁, h₂.tens k₂⟩

theorem Rel.map (h : l.Rel m f f') (k : l.RelCut U U') :
    m.RelCut (fun i => (f i).fiber.map (U i)) (f'.fiber.map U') := by
  obtain ⟨_, h₁, h₂⟩ := h
  obtain ⟨_, k₁, k₂⟩ := k
  exact ⟨_, h₁.fiber.map k₁, h₂.fiber.map k₂⟩

theorem Rel.comap (h : l.Rel m f f') (k : m.RelCut V V') :
    l.RelCut (fun i => (f i).fiber.comap (V i)) (f'.fiber.comap V') := by
  obtain ⟨_, h₁, h₂⟩ := h
  obtain ⟨_, k₁, k₂⟩ := k
  exact ⟨_, h₁.fiber.comap k₁, h₂.fiber.comap k₂⟩

variable (l m)

/-- Surjectivity on bundle morphisms at the pullback step. -/
def Lifts (F : C.Strong B) : Prop :=
  ∀ ⦃x y a b⦄ (l : F.Link x a) (m : F.Link y b), Function.Surjective (l.map m)

theorem has_map (h : Lifts F) (f : ∀ i, X i ⟶ᵦ Y i) :
    ∃ f', l.Rel m f f' := by
  obtain ⟨f', hf'⟩ := h l.pull m.pull (l.push.map m.push f)
  exact ⟨f', _, l.push.rel_map m.push _, (l.pull.relHom_iff m.pull).mpr hf'⟩

end Bridge

variable {J : Type} {E : J → J → Type}

/-- Bridge for diagrams of bundles. -/
structure DBridge (X : ∀ i, BDiag (A i) E) (x : BDiag C E) where
  app (j) : Bridge P F (fun i => (X i).obj j) (x.obj j)
  arrow {j k} (e : E j k) :
    (app j).Rel (app k) (fun i => (X i).map e) (x.map e)

namespace DBridge

variable {P F}
variable {X Y Z : ∀ i, BDiag (A i) E} {x y z : BDiag C E}
variable (l : DBridge P F X x) (m : DBridge P F Y y)
variable {n : DBridge P F Z z}
variable {M N : ∀ i, (A i).Bundle} {a b : C.Bundle}

@[implicit_reducible]
def rten (k : Bridge P F M a) :
    DBridge P F (fun i => (X i).rten (M i)) (x.rten a) where
  app j := (l.app j).tens k
  arrow e := (l.arrow e).tens k.rel_id

def Rel (f : ∀ i, X i ⟶ᴰ Y i) (f' : x ⟶ᴰ y) : Prop :=
  ∀ j, (l.app j).Rel (m.app j) (fun i => (f i).app j) (f'.app j)

theorem rel_id : l.Rel l (fun i => (X i).id) x.id := fun j => (l.app j).rel_id

variable {l m} {f : ∀ i, X i ⟶ᴰ Y i} {f' : x ⟶ᴰ y}

theorem Rel.comp {g : ∀ i, Y i ⟶ᴰ Z i} {g' : y ⟶ᴰ z}
    (k : m.Rel n g g') (h : l.Rel m f f') :
    l.Rel n (fun i => g i ∘ᴰ f i) (g' ∘ᴰ f') :=
  fun j => (k j).comp (h j)

theorem Rel.eq {g : ∀ i, X i ⟶ᴰ Y i} {g' : x ⟶ᴰ y}
    (h : l.Rel m f f') (k : l.Rel m g g') (e : ∀ᶠ i in u, f i = g i) :
    f' = g' := by
  apply BDiag.Hom.ext
  intro j
  exact (h j).eq (k j) (e.mono fun _ => congrArg fun z => BDiag.Hom.app z j)

theorem Rel.rten {p : Bridge P F M a} {q : Bridge P F N b}
    {g : ∀ i, M i ⟶ᵦ N i} {g' : a ⟶ᵦ b}
    (h : l.Rel m f f') (k : p.Rel q g g') :
    (l.rten p).Rel (m.rten q) (fun i => (f i).rten (g i)) (f'.rten g') :=
  fun j => (h j).tens k

variable (l m)

theorem has_map (h : Bridge.Lifts F) (f : ∀ i, X i ⟶ᴰ Y i) :
    ∃ f', l.Rel m f f' := by
  choose a ha using fun j => (l.app j).has_map (m.app j) h (fun i => (f i).app j)
  refine ⟨⟨a, fun {j k} e => ?_⟩, ha⟩
  exact ((ha k).comp (l.arrow e)).eq ((m.arrow e).comp (ha j))
    (.of_forall fun i => (f i).natural e)

theorem has_iso (h : Bridge.Lifts F) (f : ∀ i, X i ⟶ᴰ Y i)
    (hf : ∀ j, ∀ᶠ i in u, Function.Bijective ((f i).app j).obj) :
    ∃ e : x ≅ᴰ y, l.Rel m f e.hom := by
  obtain ⟨f', k⟩ := l.has_map m h f
  have bij (j) : Function.Bijective (f'.app j).obj := by
    obtain ⟨_, h₁, h₂⟩ := k j
    obtain ⟨h₃, h₄⟩ := P.rel_bijective h₁.obj (hf j)
    exact ⟨h₂.obj.reflect_injective h₃, h₂.obj.reflect_surjective h₄⟩
  exact ⟨⟨fun j => (f'.app j).toIso (bij j), f'.natural⟩, k⟩

end DBridge
end OAI.NumberTheory.BSD.C07

/-!
## Refrigerator limit

Assuming a transport for individual vertices, we get from finite readiness
to full refrigeration.
-/

namespace OAI.NumberTheory.BSD.C07.Trial.Cooling

open ShaFiniteness Stage Obj Filter RankCircuits.EC OrderDual

variable [RFClosed] {E : Geo} {ι κ : Type} [Finite ι] [Finite κ]
variable {S T : ArithSys} {B : AC} [B.Tensor] {u : Ultrafilter ℕ}
variable (P : AC.Transport u (fun _ => S.A) B) (F : T.A.Strong B)

/-- Link at one vertex of the refrigeration diagram. -/
structure Temp (X : ℕ → Thermos S E ι) (Y : Thermos T E ι) where
  diag (a) : DBridge P F (fun n => (X n).X a) (Y.X a)
  pkt (a b w i g r) : ((diag a).app (.slot b w)).RelCut
    (fun n => ofDual ((X n).pktCut a b w i g r)) (ofDual (Y.pktCut a b w i g r))
  wall (q a b) : (diag a).Rel (diag b) (fun n => (X n).wall q a b) (Y.wall q a b)
  mark (i s a b) : (diag a).Rel (diag b) (fun n => (X n).mark i s a b) (Y.mark i s a b)

structure Limit (E : Geo) : Prop where
  lifts : Bridge.Lifts F
  jar {ι : Type} [Finite ι] {c K} (X : ℕ → Jar S E ι c K) :
    ∃ Y : Jar T E ι c K, Nonempty (Temp P F (fun n => (X n).t) Y.t)

variable {P F}

section
variable {U : ℕ → Thermos S E ι} {V : ℕ → Thermos S E κ}
variable {U' : Thermos T E ι} {V' : Thermos T E κ}
variable {p : Plug ι κ} {x : ℚ} {N : S.A.Bundle} {N' : T.A.Bundle}
variable (lu : Temp P F U U') (lv : Temp P F V V')
variable (ln : Bridge P F (fun _ => N) N')

def Rel (f : ∀ n, Shard (U n) (V n) p x N) (f' : Shard U' V' p x N') : Prop :=
  ∀ a, (lu.diag a).Rel ((lv.diag _).rten ln) (fun n => f n a) (f' a)

theorem shard (L : Limit P F E) (f : ∀ n, Shard (U n) (V n) p x N)
    (hf : ∀ᶠ n in u, (f n).Valid) :
    ∃ f', Rel lu lv ln f f' ∧ f'.Valid := by
  have bij (a j) : ∀ᶠ n in u, Function.Bijective ((f n a).app j).obj := by
    filter_upwards [hf] with n hn
    obtain ⟨e, _, he⟩ := hn
    rw [he]
    exact ((e.iso a).app j).obj.bijective
  choose g hg using fun a =>
    (lu.diag a).has_iso ((lv.diag _).rten ln) L.lifts (fun n => f n a) (bij a)
  let e : Ice U' V' p x N' := ⟨g⟩
  refine ⟨e.shard, hg, Ice.Valid.shard ⟨?_, ?_, ?_⟩⟩
  · intro a ha b w i d r
    apply ofDual.injective
    rw [Hom.ofDual_dmap, DCut.ofDual_tens, ofDual_top, Cut.cross_bot]
    refine ((hg a (.slot b w)).comap
      ((lv.pkt _ b w (p.emb i) d r).tens ln.rel_top)).eq (lu.pkt a b w i d r) ?_
    filter_upwards [hf] with n hn
    obtain ⟨e₀, h₀, he⟩ := hn
    rw [he]
    have := congrArg ofDual (h₀.pkt ha b w i d r)
    rw [Hom.ofDual_dmap, DCut.ofDual_tens, ofDual_top, Cut.cross_bot] at this
    exact this
  · intro a b ha hb i s
    refine ((hg b).comp (lu.mark i s a b)).eq
      (((lv.mark (p.emb i) s _ _).rten ln.rel_id).comp (hg a)) ?_
    filter_upwards [hf] with n hn
    obtain ⟨e₀, h₀, he⟩ := hn
    rw [he]
    exact h₀.mark ha hb i s
  · intro a b ha hb q hq
    refine ((hg b).comp (lu.wall q a b)).eq
      (((lv.wall (WallPos.pad p.emb q) _ _).rten ln.rel_id).comp (hg a)) ?_
    filter_upwards [hf] with n hn
    obtain ⟨e₀, h₀, he⟩ := hn
    rw [he]
    exact h₀.wall ha hb q hq

end

theorem Rel.square
    {X : ℕ → Thermos S E ι}
    {U V : ℕ → Thermos S E (ι ⊕ Unit)} {W : ℕ → Thermos S E (ι ⊕ Bool)}
    {X' : Thermos T E ι}
    {U' V' : Thermos T E (ι ⊕ Unit)} {W' : Thermos T E (ι ⊕ Bool)}
    {lx : Temp P F X X'} {lu : Temp P F U U'} {lv : Temp P F V V'} {lw : Temp P F W W'}
    {M N : S.A.Bundle} {M' N' : T.A.Bundle}
    {m : Bridge P F (fun _ => M) M'} {n : Bridge P F (fun _ => N) N'}
    {x y : ℚ}
    {f : ∀ k, Shard (X k) (U k) .single x M}
    {g : ∀ k, Shard (X k) (V k) .single y N}
    {l : ∀ k, Shard (U k) (W k) .left y N}
    {r : ∀ k, Shard (V k) (W k) .right x M}
    {f' g' l' r'}
    (hf : Rel lx lu m f f') (hg : Rel lx lv n g g')
    (hl : Rel lu lw n l l') (hr : Rel lv lw m r r')
    (h : ∀ᶠ k in u, Square (f k) (g k) (l k) (r k)) :
    Square f' g' l' r' := by
  intro a v
  let w := (lw.diag (Plug.left.pad y (Plug.single.pad x a))).app v
  have h₁ := ((hl _ v).tens m.rel_id).comp (hf a v)
  have h₂ := ((hr _ v).tens n.rel_id).comp (hg a v)
  exact ((w.rel_assoc n m).comp h₁).eq
    ((w.rel_id.tens (m.rel_braid n)).comp ((w.rel_assoc m n).comp h₂))
    (h.mono fun _ sq => sq a v)

variable {fuel : Index → S.A.Bundle} {fuel' : Index → T.A.Bundle}
variable (z : ∀ i, Bridge P F (fun _ => fuel i) (fuel' i))
variable {s : Index → ℝ} {K : ℝ}

section
variable {X : ℕ → Jar S E ι 1 K} {X' : Jar T E ι 1 K}
variable (lx : Temp P F (fun n => (X n).t) X'.t) {i j : Index}

def Port.Related (p : ∀ n, Port fuel s (X n) i) (p' : Port fuel' s X' i) : Prop :=
  ∃ l : Temp P F (fun n => (p n).one.t) p'.one.t,
    Rel lx l (z i) (fun n => (p n).f) p'.f

theorem Limit.port (L : Limit P F E) (p : ∀ n, Port fuel s (X n) i)
    (h : ∀ᶠ n in u, (p n).f.Valid) :
    ∃ p', Port.Related z lx p p' ∧ p'.f.Valid := by
  obtain ⟨Y', ⟨l⟩⟩ := L.jar (fun n => (p n).one)
  obtain ⟨f', hf, hv⟩ := shard lx l (z i) L (fun n => (p n).f) h
  exact ⟨⟨Y', f'⟩, ⟨l, hf⟩, hv⟩

variable {z lx}

omit [RFClosed] in
private theorem depChoice {A : ℕ → Type*} {p : ∀ n, A n → Prop}
    (h : ∀ᶠ n in u, ∃ x, p n x) (d : ∀ n, A n) :
    ∃ f : ∀ n, A n, ∀ᶠ n in u, p n (f n) := by
  classical
  refine ⟨fun n => if h : ∃ x, p n x then h.choose else d n, ?_⟩
  filter_upwards [h] with n hn
  rw [dite_eq_left hn]
  exact hn.choose_spec

theorem Port.Related.joint
    {p : ∀ n, Port fuel s (X n) i} {q : ∀ n, Port fuel s (X n) j} {p' q'}
    (hp : Port.Related z lx p p') (hq : Port.Related z lx q q')
    (L : Limit P F E) (h : ∀ᶠ n in u, (p n).Joint (q n)) :
    p'.Joint q' := by
  obtain ⟨lp, hp⟩ := hp
  obtain ⟨lq, hq⟩ := hq
  unfold Joint at h
  obtain ⟨Y, h⟩ := h.choice
  obtain ⟨l, h⟩ := depChoice h (fun _ _ => 0)
  obtain ⟨r, h⟩ := depChoice h (fun _ _ => 0)
  obtain ⟨Y', ⟨ly⟩⟩ := L.jar Y
  obtain ⟨l', hl, vl⟩ := shard lp ly (z j) L l (h.mono fun _ => And.left)
  obtain ⟨r', hr, vr⟩ := shard lq ly (z i) L r (h.mono fun _ h => h.2.1)
  exact ⟨_, _, _, vl, vr, hp.square hq hl hr (h.mono fun _ h => h.2.2)⟩

end

include z in
theorem Limit.fridge (L : Limit P F E) (hu : u.toFilter ≤ atTop)
    (h : ∀ I : Finset Index, Ready fuel s E ι K I) :
    ∃ G : Fridge T E ι fuel', G.Valid K := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat Index
  let I (n : ℕ) := ((Set.finite_Iic n).preimage he.injOn).toFinset
  have hi (i) : ∀ᶠ n in u, i ∈ (I n : Set Index) := by
    filter_upwards [(eventually_ge_atTop (e i)).filter_mono hu] with n hn
    simpa [I]
  choose X p pv pj using fun n => h (I n)
  let Y (i : Index) := (p (hi i).exists.choose i (hi i).exists.choose_spec).one
  let q (i : Index) (n : ℕ) : Port fuel s (X n) i :=
    if hn : i ∈ (I n : Set Index) then p n i hn else ⟨Y i, fun _ => 0⟩
  have eq (i n) (hn : i ∈ (I n : Set Index)) : q i n = p n i hn := dite_eq_left hn
  have qv (i) : ∀ᶠ n in u, (q i n).f.Valid := by
    filter_upwards [hi i] with n hn
    rw [eq i n hn]
    exact pv n i hn
  obtain ⟨X', ⟨lx⟩⟩ := L.jar X
  choose p' hp' hv' using fun i => L.port z lx (q i) (qv i)
  apply Ready.fridge (scale := s)
  refine ⟨X', fun i _ => p' i, fun i _ => hv' i, fun i _ j _ hij => (hp' i).joint (hp' j) L ?_⟩
  filter_upwards [hi i, hi j] with n a b
  rw [eq i n a, eq j n b]
  exact pj n i a j b hij

end OAI.NumberTheory.BSD.C07.Trial.Cooling
