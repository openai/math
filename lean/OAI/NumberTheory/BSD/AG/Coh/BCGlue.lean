module
public import OAI.NumberTheory.BSD.AG.Coh.Over
public import OAI.NumberTheory.BSD.AG.Coh.Compare
public import OAI.NumberTheory.BSD.AG.QC.BC
import OAI.NumberTheory.BSD.AG.Coh.BC

/-!
# Gluing flat base change
-/

namespace OAI.NumberTheory.BSD.AG.Sh

variable {X Y Z W : Space} {M : Sh X} {N : Sh Y} {P : Sh Z} {Q : Sh W}
  {f : Hom Y X} {h : Hom Z X} {i : Hom W Y} {j : Hom W Z}
  {a : Map f M N} {b : Map h M P} {c : Map i N Q} {d : Map j P Q}
  {R S : Type} [CommRing R] [CommRing S]

public theorem Square.base_smul [Over S Z] [Over S W] (sq : Square a b c d)
    (hj : j.IsOver S) (s : S) : Square a (s • b) (s • c) d where
  base := sq.base
  comm x := by
    change (algebraMap S (O W) s • c).act _ = d.act ((algebraMap S (O Z) s • b).act x)
    rw [Map.smul_act, Map.smul_act, sq.comm, ← hj]
    exact funext fun _ ↦ (d.map_smulO _ _ _).symm

variable [Algebra R S]
  {X' Y' Z' W' : Space} {M' : Sh X'} {N' : Sh Y'} {P' : Sh Z'} {Q' : Sh W'}
  {f' : Hom Y' X'} {h' : Hom Z' X'} {i' : Hom W' Y'} {j' : Hom W' Z'}
  {a' : Map f' M' N'} {b' : Map h' M' P'} {c' : Map i' N' Q'} {d' : Map j' P' Q'}
  {r : Hom X' X} {u : Hom Y' Y} {v : Hom Z' Z} {w : Hom W' W}
  [Over R X] [Over R Y] [Over R Z] [Over R W]
  [Over S X'] [Over S Y'] [Over S Z'] [Over S W']
  {e : Map r M M'} {g : Map u N N'} {k : Map v P P'} {l : Map w Q Q'}

open TensorProduct

private theorem tmul (e : Map r M M') (hr : r.OverMap (algebraMap R S)) (n : ℕ) (t : S)
    (x : M.H n) :
    (BC.inflate (e.HBase hr n)).toAddMonoidHom (t ⊗ₜ[R] x) = (t • e).H n x := by
  simp [Map.smul_base_H]

public theorem MV.bc [Module.Flat R S] (s : MV a b c d) (s' : MV a' b' c' d')
    (hf : f.IsOver R) (hh : h.IsOver R) (hi : i.IsOver R) (hj : j.IsOver R)
    (hf' : f'.IsOver S) (hh' : h'.IsOver S) (hi' : i'.IsOver S) (hj' : j'.IsOver S)
    (ha : Square a e g a') (hb : Square b e k b') (hc : Square c g l c') (hd : Square d k l d')
    (hr : r.OverMap (algebraMap R S)) (hu : u.OverMap (algebraMap R S))
    (hv : v.OverMap (algebraMap R S)) (hw : w.OverMap (algebraMap R S))
    (hg : ∀ n, BC (g.HBase hu n)) (hk : ∀ n, BC (k.HBase hv n)) (hl : ∀ n, BC (l.HBase hw n)) :
    ∀ n, BC (e.HBase hr n) :=
  fun n ↦ BC.iff_inflate.mpr <| s.bijective_tensor (T := S) s' hf hh hi hj
    (· • e) (· • g) (· • k) (· • l) _ _ _ _
    (ha.base_smul hf') (hb.base_smul hh') (hc.base_smul hi') (hd.base_smul hj')
    (tmul e hr) (tmul g hu) (tmul k hv) (tmul l hw)
    (fun m ↦ (hg m).bijective_inflate) (fun m ↦ (hk m).bijective_inflate)
    (fun m ↦ (hl m).bijective_inflate) n

end OAI.NumberTheory.BSD.AG.Sh
