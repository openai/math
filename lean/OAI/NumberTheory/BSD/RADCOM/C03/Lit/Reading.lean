module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Mold
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet Filter Topology OAI.NumberTheory.HeckeWeil.AR

structure Reading (W : Coh) (ob : Mold → Prop)
    (adm : {X Y : Mold} → X.Mat Y → Prop) where
  obj : Mold → W.C.Ob
  obj_one : obj 1 = 1
  obj_add (X Y) : obj (X+Y) = obj X ⊞ obj Y
  obj_mul (X Y) : obj (X*Y) = obj X * obj Y
  neutral {X} : ob X → W.Neutral (obj X)

  map {X Y : Mold} : X.Mat Y → W.G.Arr
  map_on {X Y : Mold} (A : X.Mat Y) :
    map A :ₒ W.η.ob (obj X) ⟶ W.η.ob (obj Y)
  map_id {X} : ob X → map X.id = (W.η.ob (obj X)).id
  map_add {X Y : Mold} {A B : X.Mat Y} :
    adm A → adm B → map (A+B) = map A + map B
  map_comp {X Y Z : Mold} {B : Y.Mat Z} {A : X.Mat Y} :
    adm B → adm A → map (B.comp A) = map B ⊚ map A
  map_ten {X Y Z T : Mold} {A : X.Mat Y} {B : Z.Mat T} :
    adm A → adm B → map (A.ten B) = map A * map B

  map_fst {X Y} : ob X → ob Y → X.grade = Y.grade →
    map (X.fst Y) = (W.η.ob (obj X)).fst (W.η.ob (obj Y))
  map_snd {X Y} : ob X → ob Y → X.grade = Y.grade →
    map (X.snd Y) = (W.η.ob (obj X)).snd (W.η.ob (obj Y))
  map_swap {X Y} : ob X → ob Y →
    map (X.swap Y) = (W.η.ob (obj X)).swap (W.η.ob (obj Y))
  map_lunit {X} : ob X → map X.lunit = (W.η.ob (obj X)).id
  map_runit {X} : ob X → map X.runit = (W.η.ob (obj X)).id
  map_assoc {X Y Z} : ob X → ob Y → ob Z →
    map (X.assoc Y Z) = (W.η.ob (obj X) * W.η.ob (obj Y) * W.η.ob (obj Z)).id

  ultra : Ultrafilter ℕ
  ultra_le : (ultra : Filter ℕ) ≤ divFilter
  rank {X Y : Mold} {A : X.Mat Y} :
    adm A → Tendsto A.rate ultra (𝓝 (len (map A)))

namespace Reading

variable {W : Coh} {ob : Mold → Prop} {adm : {X Y : Mold} → X.Mat Y → Prop}
variable (R : W.Reading ob @adm) {X Y : Mold}

attribute [simp] obj_one obj_add obj_mul

@[simp] lemma map_src (A : X.Mat Y) : (R.map A).src = W.η.ob (R.obj X) := (R.map_on A).src
@[simp] lemma map_tgt (A : X.Mat Y) : (R.map A).tgt = W.η.ob (R.obj Y) := (R.map_on A).tgt

end Reading

end OAI.NumberTheory.BSD.RADCOM.Coh
