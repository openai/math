module
public import OAI.NumberTheory.BSD.C11.Mural.Linearize
public import OAI.NumberTheory.BSD.Cat.CutProd
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

/-! # Binary products of framed gradings -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Finite ι] [Finite κ]
variable {C : Stage} {X Y X' Y' : C.Obj}

namespace Net

omit [Finite ι]
variable (N : Net ι X.Cut) (N' : Net ι X'.Cut)

def prodCut : Net ι (X ×ₒ X').Cut where
  toFun s := (N s).prod (N' s)
  map_bot' := by simp
  map_top' := by simp
  map_inf' _ _ := by rw [map_inf, map_inf, Cut.prod_inf]
  map_sup' _ _ := by rw [map_sup, map_sup, Cut.prod_sup]

@[simp] theorem prodCut_apply (s) : (N.prodCut N') s = (N s).prod (N' s) := rfl
@[simp] theorem prodCut_lo (i) : (N.prodCut N').lo i = (N.lo i).prod (N'.lo i) := rfl
@[simp] theorem prodCut_hi (i) : (N.prodCut N').hi i = (N.hi i).prod (N'.hi i) := rfl

end Net

theorem diag_prodMap {J : Type} [Finite J]
    {p : J → X ⟶ₒ X} {q : J → X' ⟶ₒ X'}
    (hp : Diag p) (hq : Diag q) : Diag (fun j => (p j).prodMap (q j)) := by
  let := Fintype.ofFinite J
  apply Diag.of_orth
  · intro j k h
    change (p j * p k).prodMap (q j * q k) = 0
    rw [hp.orth h, hq.orth h]; rfl
  · rw [finsum_eq_sum_of_fintype]
    suffices ∑ j, (p j).prodMap (q j) = (∑ j, p j).prodMap (∑ j, q j) by
      rw [this, hp.sum_univ, hq.sum_univ]; rfl
    ext; simp
    exact Prod.ext (map_sum (fst X X') _ _) (map_sum (snd X X') _ _)

namespace Mural
variable (m : Mural ι X Y) (n : Mural ι X' Y')

theorem plan_prod :
    Plan (m.net.prodCut n.net)
      (fun i => (m.net.hi i).incl.prodMap (n.net.hi i).incl)
      (fun i => (m.paint i).prodMap (n.paint i))
      (fun i => (m.pin i).prodMap (n.pin i)) where
  dom i := by simp [Cut.prodMap_range]
  ker i := by
    rw [Cut.prodMap_ker, Net.prodCut_lo, Cut.prodMap_comap_prod, m.plan.ker, n.plan.ker]
  diag := diag_prodMap m.diag n.diag
  range i := by simp [Cut.prodMap_range, range_paint, range_pin]

def prod : Mural ι (X ×ₒ X') (Y ×ₒ Y') := (m.plan_prod n).build

@[simp] theorem net_prod : (m.prod n).net = m.net.prodCut n.net := rfl

@[simp] theorem pin_prod (i) :
    (m.prod n).pin i = (m.pin i).prodMap (n.pin i) :=
  congrFun (m.plan_prod n).pin_build i

@[simp] theorem piece_prod (i) :
    (m.prod n).piece i = (m.piece i).prod (n.piece i) := by
  rw [← range_pin, pin_prod, Cut.prodMap_range, range_pin, range_pin]

theorem presents_prod (i) :
    (m.prod n).Presents i ((m.net.hi i).incl.prodMap (n.net.hi i).incl)
      ((m.paint i).prodMap (n.paint i)) :=
  (m.plan_prod n).presents i

@[simp] theorem ink_prod (i x y) :
    (m.prod n).Ink i x y ↔ m.Ink i x.1 y.1 ∧ n.Ink i x.2 y.2 := by
  rw [(m.presents_prod n i).ink_iff]
  exact ⟨by rintro ⟨⟨u,v⟩,rfl,rfl⟩; exact ⟨m.ink_paint i u,n.ink_paint i v⟩,
    fun ⟨⟨u,h,h'⟩,⟨v,k,k'⟩⟩ => ⟨(u,v),Prod.ext h k,Prod.ext h' k'⟩⟩

@[simp] theorem split_prod (U V) :
    (m.prod n).Split (Cut.prod U V) ↔ m.Split U ∧ n.Split V := by
  simp [Split, Cut.prodMap_map_prod, forall_and]

@[simp] theorem apply_prod (i U V) :
    (m.prod n).apply i (Cut.prod U V) = (m.apply i U).prod (n.apply i V) := by
  rw [(m.presents_prod n i).apply_eq, Cut.prodMap_comap_prod, Cut.prodMap_map_prod]; rfl

@[simp] theorem back_prod (i U V) :
    (m.prod n).back i (Cut.prod U V) = (m.back i U).prod (n.back i V) := by
  rw [(m.presents_prod n i).back_eq, Cut.prodMap_comap_prod, Cut.prodMap_map_prod]; rfl

theorem tracks_fst : (m.prod n).Tracks m id (fst _ _) (fst _ _) :=
  fun _ _ _ t => ((m.ink_prod n ..).mp t).1

theorem tracks_snd : (m.prod n).Tracks n id (snd _ _) (snd _ _) :=
  fun _ _ _ t => ((m.ink_prod n ..).mp t).2

theorem tracks_inl : m.Tracks (m.prod n) id (inl _ _) (inl _ _) :=
  fun _ _ _ t => (m.ink_prod n ..).mpr ⟨t,n.ink_zero _⟩

theorem tracks_inr : n.Tracks (m.prod n) id (inr _ _) (inr _ _) :=
  fun _ _ _ t => (m.ink_prod n ..).mpr ⟨m.ink_zero _,t⟩

section
variable {A B A' B' : C.Obj} {p : Mural κ A B} {q : Mural κ A' B'}
variable {m n}

theorem Tracks.prod {e f g f' g'} (h : m.Tracks p e f g) (h' : m.Tracks q e f' g') :
    m.Tracks (p.prod q) e (f.prod f') (g.prod g') :=
  fun _ _ _ t => (p.ink_prod q ..).mpr ⟨h t,h' t⟩

theorem Tracks.prodMap {e f g f' g'} (h : m.Tracks p e f g) (h' : n.Tracks q e f' g') :
    (m.prod n).Tracks (p.prod q) e (f.prodMap f') (g.prodMap g') :=
  ((m.tracks_fst n).trans h).prod ((m.tracks_snd n).trans h')

theorem Matches.prod {e f g f' g'} (h : m.Matches p e f g) (h' : n.Matches q e f' g') :
    (m.prod n).Matches (p.prod q) e (f.prod f') (g.prod g') :=
  .of_tracks (h.tracks.prodMap h'.tracks)

end

theorem linearize_prod (e : ι ≃ κ) (he : Monotone e) :
    (m.prod n).linearize e he = (m.linearize e he).prod (n.linearize e he) :=
  (m.prod n).linearize_eq e he
    ((m.tracks_linearize e he).prodMap (n.tracks_linearize e he))

@[simp] theorem linear_prod [C.Full] (U V) :
    (m.prod n).linear (Cut.prod U V) = (m.linear U).prod (n.linear V) := by
  rw [← linear_toLinear, ← m.linear_toLinear, ← n.linear_toLinear]
  unfold toLinear
  rw [linearize_prod, linear_eq_iSup, linear_eq_iSup, linear_eq_iSup, Cut.prod_iSup]
  simp only [apply_prod]

end Mural
end OAI.NumberTheory.BSD
