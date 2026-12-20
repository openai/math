module

public import OAI.NumberTheory.BSD.C02.Launch.RawAPI
public import OAI.NumberTheory.BSD.Cat.Cyl.API
import OAI.NumberTheory.BSD.C02.Mosaic.Assembly
import OAI.NumberTheory.BSD.C02.Mosaic.Dispatch

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G
open HeckeWeil.AR Shape

namespace Kit
variable {V : Type} {ν : V → ℝ} (K : Kit ν) (P : K.G.Replica)
  {x y : Shape K.F} {a b : Atom K.F} {I J : Slots}

def post (I : Slots) (a : Atom K.F) : Pixel K.S (reg I a) (P.M.obj (array I a)) where
  cut z := P.cut (K.plate z)
  map_bot := by rw [map_bot,map_bot]
  map_top := by rw [map_top,map_top]
  map_inf _ _ := by rw [map_inf,map_inf]
  map_sup _ _ := by rw [map_sup,map_sup]
  len_cut z := by rw [P.len_cut,P.mass,K.len_plate]
  pos := (mass_pos _).trans_eq (P.mass _).symm

theorem block (z : I → K.Icon J a) :
    K.post P (I.prod J) a (objAct (Win.fuse I J a.reg) (objStack I z)) =
      Finset.univ.sup fun i : I =>
        (P.M.map (Tiles.slot a J i).hom).map (K.post P J a (z i)) := by
  change P.cut (K.G.single ((K.G.row a).block z)) = _
  rw [Tiles.single_block,Tiles.pack_eq_sup,map_finset_sup]
  exact Finset.sup_congr rfl (fun i _ => P.cut_push ..)

def arrays : ArrayLaunch K.S P.M where
  post := K.post P
  vol_array _ _ := (P.mass _).trans (mass_array ..)
  perm I J a e z :=
    (congrArg P.cut (K.G.single_perm (I:=I) (J:=J) (a:=a) e z)).trans (P.cut_push ..)
  ctrl I _ _ g z :=
    (congrArg P.cut (K.G.single_ctrl (I:=I) g z)).trans (P.cut_push ..)
  mix I a g z :=
    (congrArg P.cut (K.G.single_mix (I:=I) (a:=a) g z)).trans (P.cut_push ..)
  block _ _ _ := K.block P
  cylR I J a b z := by
    refine (congrArg P.cut (Indicators.cylR_plate K.S.X (I:=I) (a:=a) z b J).symm).trans ?_
    refine (P.cut_box (K.plate z) ⊤).trans ?_
    rw [map_top]; rfl
  cylL I J a b z := by
    refine (congrArg P.cut (Indicators.cylL_plate K.S.X (J:=J) (b:=b) a I z).symm).trans ?_
    refine (P.cut_box ⊤ (K.plate z)).trans ?_
    rw [map_top]; rfl

theorem price (p : K.G.Pt x) : (K.shaped P).h x (P.cut p) = K.h p :=
  congrArg K.h (P.cut.symm_apply_apply p)

theorem specialize_cut (v : V) (p : K.G.Pt x) :
    ((K.raw P).con x).spec v (P.cut p) = K.spec v p :=
  congrArg (K.spec v) (P.cut.symm_apply_apply p)

theorem card (I : Slots) (a : Atom K.F) :
    Postcard K.Λ (K.raw P) (x:=array I a) (K.post P I a) where
  h_cut z := by
    refine ((K.price P (K.plate z)).trans (K.h_plate z)).trans ?_
    change _ = ↑(K.Λ * (P.M.obj (array I a)).vol) * K.S.h (ind z)
    rw [P.mass]; rfl
  local_inf v _ _ z w := by
    change len (((K.raw P).con _).spec v (P.cut (K.plate z)) _ ⊓
      ((K.raw P).con _).spec v (P.cut (K.plate w)) _) =
      K.Λ * (P.M.obj (array I a)).vol * _
    rw [K.specialize_cut,K.specialize_cut,P.mass]
    exact K.len_spec_meet ..

def launch : RawLaunch K.S K.Λ (K.shaped P) where
  toArrayLaunch := K.arrays P
  card := K.card P
  coverage Q arr iso prod x X := by
    change P.Cut x at X
    obtain ⟨p,rfl⟩ := P.cut.surjective X
    refine K.G.from_array (fun x q => Q x (P.cut q)) ?_ ?_ ?_ x p
    · intro x y p q hp hq
      rw [P.cut_pair]
      exact prod _ _ _ _ hp hq
    · intro x y e he p hp
      rw [P.cut_move]
      refine iso x y (e.iso he) _ ?_ hp
      change (K.shaped P).h y ((P.M.map e.hom).map (P.cut p)) = _
      rw [← P.cut_move he,K.price,K.price,K.h_move]
    · intro I a p
      obtain ⟨z,rfl⟩ := K.plate.surjective p
      exact arr I a z

end Kit

public theorem result [BSD.Cylinders] : RawLaunchAPI where
  make S _ ht hr Λ hΛ := by
    let K := Kit.mk S ht hr Λ hΛ
    obtain ⟨P⟩ := K.G.replica
    exact ⟨K.shaped P,K.laws P,⟨K.launch P⟩⟩

end OAI.NumberTheory.BSD.C02.Mosaic
