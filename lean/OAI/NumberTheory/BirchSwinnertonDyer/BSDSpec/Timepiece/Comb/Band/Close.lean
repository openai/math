module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Band.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.LM.Tools

/-!
# The band argument
-/

@[expose] public noncomputable section

/-! ## Transporting the grid on good entries -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Comb

namespace Band

variable {A : Type*} {B : Type*} [Ring A] [Ring B]

namespace Change

def Rel (f : Change A B) (x : A) (y : B) : Prop :=
  x ∈ f.good ∧ f.map x = y

variable {f : Change A B} {a b : A} {x y : B}

lemma Rel.zero : f.Rel 0 0 := ⟨f.good.zero_mem,map_zero _⟩

lemma Rel.one : f.Rel 1 1 := ⟨f.good.one_mem,f.one⟩

lemma Rel.add (h : f.Rel a x) (k : f.Rel b y) : f.Rel (a+b) (x+y) :=
  ⟨f.good.add_mem h.1 k.1, by rw [map_add,h.2,k.2]⟩

lemma Rel.neg (h : f.Rel a x) : f.Rel (-a) (-x) :=
  ⟨f.good.neg_mem h.1, by rw [map_neg,h.2]⟩

lemma Rel.sub (h : f.Rel a x) (k : f.Rel b y) : f.Rel (a-b) (x-y) :=
  ⟨f.good.sub_mem h.1 k.1, by rw [map_sub,h.2,k.2]⟩

lemma Rel.mul (h : f.Rel a x) (k : f.Rel b y) : f.Rel (a*b) (x*y) :=
  ⟨f.good.mul_mem h.1 k.1, by rw [f.mul h.1 k.1,h.2,k.2]⟩

lemma Rel.transfer (h : f.Rel a x) (k : f.Rel b y) (e : a=b) : x=y := by rw [← h.2,e,k.2]

end Change

/-- A change good on all support rings. -/
structure Window (G : Grid A) (B : Type*) [Ring B] extends Change A B where
  reg_le (s) : G.reg s ≤ good

namespace Window

variable {G : Grid A} (D : Window G B)

def image (s : Finset G.Axis) : Subring B where
  carrier := D.map '' (G.reg s : Set A)
  zero_mem' := ⟨0,(G.reg s).zero_mem,map_zero _⟩
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,(G.reg s).neg_mem hx,map_neg _ x⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,(G.reg s).add_mem hx hy,map_add _ x y⟩
  one_mem' := ⟨1,(G.reg s).one_mem,D.one⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,(G.reg s).mul_mem hx hy,D.mul (D.reg_le s hx) (D.reg_le s hy)⟩

def rail (i : G.Axis) (k : G.Kind) : Rail B where
  scale := (G.rail i k).scale
  pos := (G.rail i k).pos
  high m a := D.map ((G.rail i k).high m a)
  high_mul m a b := by rw [← D.mul, Rail.high_mul] <;> exact D.reg_le _ (G.high_mem ..)
  high_start m := by rw [Rail.high_start,D.one]
  high_stop m := by rw [Rail.high_stop,map_zero]

lemma high (i k m a) : D.Rel ((G.rail i k).high m a) ((D.rail i k).high m a) :=
  ⟨D.reg_le _ (G.high_mem ..),rfl⟩

lemma part (i k m a b) : D.Rel ((G.rail i k).part m a b) ((D.rail i k).part m a b) :=
  (D.high ..).sub (D.high ..)

def grid : Grid B where
  Axis := G.Axis
  infinite := G.infinite
  Kind := G.Kind
  reg := D.image
  mono _ _ h := Set.image_mono (G.mono h)
  commute {s t} h := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [Commute, SemiconjBy, ← D.mul (D.reg_le s hx) (D.reg_le t hy),
      ← D.mul (D.reg_le t hy) (D.reg_le s hx), G.commute h x hx y hy |>.eq]
  size := G.size
  rail := D.rail
  scale_rail := G.scale_rail
  high_mem i k m a := ⟨_,G.high_mem i k m a,rfl⟩
  binary i k m l j hj := by
    obtain ⟨s,hs,t,ht,p,q⟩ := G.binary i k m l j hj
    exact ⟨_,⟨s,hs,rfl⟩,_,⟨t,ht,rfl⟩,
      by rw [← D.mul (D.reg_le _ hs) (D.reg_le _ ht),p]; exact (D.part ..).2,
      by rw [← D.mul (D.reg_le _ ht) (D.reg_le _ hs),q]; exact (D.part ..).2⟩

def frame {I : Type} (F : G.Frame I) : D.grid.Frame I := ⟨F.axis,F.kind⟩

def back {I : Type} (F : D.grid.Frame I) : G.Frame I := ⟨F.axis,F.kind⟩

lemma high_track {I : Type} (F : G.Frame I) (i : I) (m a) :
    D.Rel ((F.track i).high m a) (((D.frame F).track i).high m a) := D.high ..

def Sound : Prop :=
  ∀ (P : G.Pair) m n t, D.Rel ((P.track false).total (P.track true) m n t)
    (((D.frame P).track false).total ((D.frame P).track true) m n t)

private lemma isTotal (h : G.HasTotal) (P : G.Pair) (m n : ℤ) (t : ℝ) :
    (P.track false).IsTotal (P.track true) m n t ((P.track false).total (P.track true) m n t) := by
  rw [Rail.total, _root_.dite_eq_left (h P m n t).exists]
  exact (h P m n t).exists.choose_spec

lemma sound (h : G.HasTotal) (h' : D.grid.HasTotal)
    (good : ∀ (P : G.Pair) m n t, (P.track false).total (P.track true) m n t ∈ D.good) : D.Sound := by
  intro P m n t
  refine ⟨good .., (h' (D.frame P) m n t).unique ?_ (isTotal h' ..)⟩
  have hx := isTotal h P m n t
  have r : D.Rel _ _ := ⟨good P m n t,rfl⟩
  constructor
  · intro a b ha
    have s := (D.high_track P false m a).mul (D.high_track P true n b)
    exact (r.mul s).transfer s (hx.1 a b ha)
  · intro a b ha
    have s := (Change.Rel.one.sub (D.high_track P false m a)).mul
      (Change.Rel.one.sub (D.high_track P true n b))
    exact (r.mul s).transfer .zero (hx.2 a b ha)

end Window

end Band

end BSDSpec.Timepiece.Comb

/-! ## Transporting Laurent matrices on good entries -/

namespace BSDSpec.Timepiece.Comb

namespace Band

variable {A : Type*} {B : Type*} [Ring A] [Ring B] {I J : Type}

namespace Change

def Along (f : Change A B) (u : LM I A) (v : LM I B) : Prop :=
  ∀ i j, f.Rel (u.entry i j) (v.entry i j)

variable {f : Change A B} {u u' : LM I A} {v v' : LM I B}

lemma Along.transfer (h : f.Along u v) (k : f.Along u' v') (e : u=u') : v=v' := by
  cases v; cases v'; congr
  exact funext fun i => funext fun j => (h i j).transfer (k i j) (by rw [e])

lemma Along.zero : f.Along (0 : LM I A) 0 := by
  intro i j
  rw [Calculus.zero,Calculus.zero]
  exact .zero

lemma Along.one : f.Along (1 : LM I A) 1 := by
  intro i j
  rw [Calculus.one,Calculus.one]
  split
  · exact .one
  · exact .zero

lemma Along.diagonal {x : (I → ℤ) → A} {y : (I → ℤ) → B}
    (h : ∀ i, f.Rel (x i) (y i)) : f.Along (diagonal x) (diagonal y) := by
  intro i j
  rw [Calculus.diagonal_entry,Calculus.diagonal_entry]
  split
  · exact h i
  · exact .zero

lemma Along.add (h : f.Along u v) (k : f.Along u' v') : f.Along (u+u') (v+v') := by
  intro i j
  rw [Calculus.add,Calculus.add]
  exact (h i j).add (k i j)

lemma Along.sum {ι : Type*} (s : Finset ι) {u : ι → LM I A} {v : ι → LM I B}
    (h : ∀ i, f.Along (u i) (v i)) : f.Along (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .zero
  | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha]; exact (h a).add ih

lemma Along.nsmul (h : f.Along u v) (n : ℕ) : f.Along (n • u) (n • v) := by
  induction n with
  | zero => rw [zero_smul,zero_smul]; exact .zero
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact ih.add h

lemma Along.onAxes (h : f.Along u v) (e : I ↪ J) : f.Along (onAxes e u) (onAxes e v) := by
  intro i j
  rw [Calculus.onAxes_entry,Calculus.onAxes_entry]
  split
  · exact h _ _
  · exact .zero

lemma Along.ite (p : Prop) [Decidable p] (h : f.Along u v) (k : f.Along u' v') :
    f.Along (if p then u else u') (if p then v else v') := by
  split <;> assumption

lemma Along.mul (h : f.Along u v) (k : f.Along u' v') : f.Along (u*u') (v*v') := by
  intro i j
  rw [LM.entry_mul,LM.entry_mul]
  have x := fun l => (h i l).mul (k l j)
  refine ⟨?_, (map_finsum _ (LM.mul_finite ..)).trans (finsum_congr fun l => (x l).2)⟩
  rw [finsum_eq_sum _ (LM.mul_finite ..)]
  exact f.good.sum_mem fun l _ => (x l).1

lemma Along.sub (h : f.Along u v) (k : f.Along u' v') : f.Along (u-u') (v-v') := by
  intro i j
  rw [LM.entry_sub,LM.entry_sub]
  exact (h i j).sub (k i j)

end Change

namespace Window

variable {G : Grid A} (D : Window G B)

lemma along_strip (F : G.Frame I) (i a b) :
    D.Along (F.strip i a b) ((D.frame F).strip i a b) :=
  .diagonal (fun _ => D.part ..)

variable {D}

lemma Sound.along_high (h : D.Sound) (P : G.Pair) (t) :
    D.Along (P.high t) ((D.frame P).high t) :=
  .diagonal (fun _ => h P ..)

lemma Sound.loss (h : D.Sound) {P : G.Pair} {b : ℝ}
    {u : LM Bool A} {v : LM Bool B} (r : D.Along u v)
    (l : Loss P u b) : Loss (D.frame P) v b := by
  intro t
  have k := r.mul (h.along_high P t)
  exact ((h.along_high P _).mul k).transfer k (l t)

variable (D)

def push (D : Window G B) (u : LM I A) : LM I B := u.map D.map

lemma along_supported [Fintype I] {F : G.Frame I} {u : LM I A}
    (h : F.Supported u) : D.Along u (D.push u) :=
  fun i j => ⟨D.reg_le _ (h i j),rfl⟩

lemma supported [Fintype I] {F : G.Frame I} {u : LM I A}
    (h : F.Supported u) : (D.frame F).Supported (D.push u) :=
  fun i j ↦ ⟨_,h i j,(D.along_supported h i j).2⟩

end Window

end Band

end BSDSpec.Timepiece.Comb

/-! ## Transporting seam systems on good entries -/

namespace BSDSpec.Timepiece.Comb

namespace Band.Window.Sound

variable {A : Type*} {B : Type*} [Ring A] [Ring B]
variable {G : Grid A} {D : Window G B} (h : D.Sound)
variable {P Q T : G.Pair} {r s t : ℝ} {p : Nat.Primes} {W : Weft G} {I : Type}

def slot (U : Slot P r) : Slot (D.frame P) r where
  write i a := D.push (U.write i a)
  supported i a := D.supported (U.supported i a)
  range i a := by
    have u := D.along_supported (U.supported i a)
    exact ((D.along_strip P i a (a+r)).mul u).transfer u (U.range i a)
  fix i a := by
    have s := D.along_strip P i a (a+r)
    exact ((D.along_supported (U.supported i a)).mul s).transfer s (U.fix i a)
  common i a j b := by
    have u := D.along_supported (U.supported i a)
    exact (u.mul (D.along_supported (U.supported j b))).transfer u (U.common ..)
  filtered i a := h.loss (D.along_supported (U.supported i a)) (U.filtered i a)

lemma write (U : Slot P r) (i a) : D.Along (U.write i a) ((h.slot U).write i a) :=
  D.along_supported (U.supported i a)

lemma rep (U : Slot P r) : D.Along U.rep (h.slot U).rep := h.write U false 0

lemma restricts {U : Slot P r} {V : Slot Q s} (k : U.Restricts V) :
    (h.slot U).Restricts (h.slot V) :=
  ((h.rep _).mul (h.rep _)).transfer (h.rep _) k

lemma flip {U : Slot P r} {V : Slot Q s} (k : U.Flip V) : (h.slot U).Flip (h.slot V) :=
  ((h.rep _).mul ((h.rep _).onAxes _)).transfer (h.rep _) k

lemma leaf {U : Slot P r} {V : Slot Q s} (k : Leaf U V) : Leaf (h.slot U) (h.slot V) := by
  intro a b
  have x := (h.write U false a).onAxes xy
  have y := (h.write V true b).onAxes yz
  exact (x.mul y).transfer (y.mul x) (k a b)

lemma along_path (U : Slot P r) (V : Slot Q s) :
    D.Along (path U V) (path (h.slot U) (h.slot V)) :=
  ((h.write U _ _).onAxes _).mul ((h.write V _ _).onAxes _)

lemma triangle {U : Slot P r} {V : Slot Q s} {Z : Slot T t} (k : Triangle U V Z) :
    Triangle (h.slot U) (h.slot V) (h.slot Z) :=
  ((h.along_path _ _).mul ((h.rep _).onAxes _)).transfer (h.along_path _ _) k

def weft (W : Weft G) : Weft D.grid where
  slot P r := h.slot (W.slot (D.back P) r)
  shrink P _ _ e := h.restricts (W.shrink (D.back P) e)
  reverse P r := h.flip (W.reverse (D.back P) r)
  leaf F r s := h.leaf (W.leaf (D.back F) r s)
  triangle F r s := h.triangle (W.triangle (D.back F) r s)

lemma probe (W : Weft G) (P : G.Pair) (Z : Probe) :
    D.Rel (Z.run W P) (Z.run (h.weft W) (D.frame P)) := by
  let c := (P.track false).scale
  apply Change.Along.sum Finset.univ ?_ Z.cell Z.cell
  intro i
  have piece := D.along_strip P false (c * Z.lo i) (c * Z.hi i)
  have w := h.write (W.slot P (c * Z.r)) false
  exact (((piece.mul (w (c * Z.back i))).mul
    (D.along_strip P false _ _)).mul (w (c * Z.go i))).mul piece

lemma branch {U : Slot P r} {a b : LM Bool A} {a' b' : LM Bool B}
    (ha : D.Along a a') (hb : D.Along b b') {i j} (k : OnBranch U a b s i j) :
    OnBranch (h.slot U) a' b' s i j := by
  obtain ⟨t,ht,V,d,x,y⟩ := k
  exact ⟨t, ht, h.slot V, h.restricts d,
    ((h.rep _).mul ha).transfer ((h.rep _).nsmul _) x,
    ((h.rep _).mul hb).transfer ((h.rep _).nsmul _) y⟩

lemma addMask {F : G.Frame I} {m m'}
    (k : AddMask W F m) (a : ∀ e r, D.Along (m e r) (m' e r)) :
    AddMask (h.weft W) (D.frame F) m' := by
  intro v r s
  have z := h.along_path (W.slot (F.along (xy.trans v)) r) (W.slot (F.along (yz.trans v)) s)
  exact (z.mul ((a _ _).onAxes _)).transfer
    (z.mul (((a _ _).onAxes _).add ((a _ _).onAxes _))) (k v r s)

lemma calibrated {F : G.Frame I} (k : Calibrated W F) :
    Calibrated (h.weft W) (D.frame F) := by
  obtain ⟨m,n,a,b,c⟩ := k
  have x := fun e r ↦ D.along_supported ((c e).1 r).1
  have y := fun e r ↦ D.along_supported ((c e).1 r).2
  refine ⟨fun e r ↦ D.push (m e r),fun e r ↦ D.push (n e r),
    h.addMask a x,h.addMask b y,?_⟩
  intro e
  rw [show (D.frame F).along e = D.frame (F.along e) from rfl]
  refine ⟨fun r ↦ ⟨D.supported ((c e).1 r).1,D.supported ((c e).1 r).2⟩,fun t => ?_⟩
  obtain ⟨r,d,z,u,v⟩ := (c e).2 t
  refine ⟨r,d,?_⟩
  rw [show (h.weft W).slot _ r = h.slot (W.slot (F.along e) r) from rfl]
  exact ⟨h.branch (x e r) (y e r) z,h.branch (x e r) (y e r) u,h.branch (x e r) (y e r) v⟩

def tune (u : Tuning p W) : Tuning p (h.weft W) where
  chart := u.chart
  size := u.size
  cells j i m a := congrArg D.map (u.cells j i m a)
  seam j e r := ⟨h.restricts (u.seam j e r).1,h.restricts (u.seam j e r).2⟩
  calibration e := by
    rw [show uniform (G := D.grid) e (u.chart 0) = D.frame (uniform e (u.chart 0)) from rfl]
    exact h.calibrated (u.calibration e)

section
open scoped Classical
variable {U : Slot P r} {J : Type} [Fintype J] {b : J → ℝ} {V : ∀ j, Slot P (b j)}

def split (S : Split U V) : Split (h.slot U) (fun j => h.slot (V j)) where
  put j := D.push (S.put j)
  supported j := D.supported (S.supported j)
  projects j := h.restricts (S.projects j)
  output j := by
    have x := D.along_supported (S.supported j)
    exact ((h.rep U).mul x).transfer x (S.output j)
  input j := by
    have x := D.along_supported (S.supported j)
    exact (x.mul (h.rep _)).transfer x (S.input j)
  read i j := ((h.rep _).mul (D.along_supported (S.supported j))).transfer
    (.ite _ (h.rep _) .zero) (S.read i j)
  surjective := (Change.Along.sum _ fun j ↦ D.along_supported (S.supported j)).transfer
    (h.rep _) S.surjective

lemma cost {S : Split U V} (c : S.Cost s) : (h.split S).Cost s :=
  fun j => h.loss (D.along_supported (S.supported j)) (c j)

def paint (K : Paint p U) : Paint p (h.slot U) := ⟨_,h.split K.split⟩

lemma mask (K : Paint p U) : D.Along K.mask (h.paint K).mask :=
  .sum _ fun i => (D.along_supported (K.split.supported i)).nsmul _

end

variable {F : G.Frame I}

def colors (K : Colors p W F t) : Colors p (h.weft W) (D.frame F) t where
  pos := K.pos
  paint e r := h.paint (K.paint e r)
  cost e r := h.cost (K.cost e r)
  add := h.addMask K.add fun e r => h.mask (K.paint e r)
  shrink e _ _ rs i := h.restricts (K.shrink e rs i)

lemma mask_colors (K : Colors p W F t) (e r) :
    D.Along (K.paint e r).mask ((h.colors K).paint e r).mask := h.mask (K.paint e r)

end Band.Window.Sound

end BSDSpec.Timepiece.Comb

/-! ## Closing the band argument -/

namespace BSDSpec.Timepiece.Comb

namespace Band

universe u v

open BSD.SharedCat
open _root_.CategoryTheory CategoryTheory Limits

/-- Single-phase input (allow a sub-width on the same edge). -/
def Criterion (p : Nat.Primes) : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
    {X : C} (_ : ((p:ℕ) : End X) = 0)
    {G : Grid (End X)}, G.HasTotal ∧
      ∀ {I : Type} (_ : Fin ((p:ℕ)+1) ↪ I) {F : G.Frame I} (e : Bool ↪ I)
        {W : Weft G} (_ : Tuning p W)
        {B : ℝ} (K : Colors p W F B)
        {r a R : ℝ}, 0 < r → r ≤ a → a ≤ R →
        Approves p W (F.along e) (phase p a) →
        Loss (F.along e) (K.paint e r).mask (B*R/(p:ℝ))

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C} {p : Nat.Primes}
variable {G : Grid (End X)} {W : Weft G} {S : Spin len p X}

theorem close (hk : ((p:ℕ) : End X) = 0) (tune : Tuning p W) (sig : Signals W S)
    (total : G.HasTotal)
    (safe : ∀ (P : G.Pair) m n t, (P.track false).total (P.track true) m n t ∈ good S)
    (criterion : Criterion.{u,max u v} p) :
    StrongBand W S := by
  intro I large F B K e r R hr hR E t
  let P := F.along e
  let A : LM Bool (End X) := diagonal (fun _ => E)
  have comm : A * P.high t = P.high t * A := by
    unfold A Grid.Frame.high
    rw [← map_mul, ← map_mul]
    exact congrArg diagonal (funext fun _ ↦ (safe P _ _ t _).eq.symm)
  let H := P.high (t - B*R/(p:ℝ))
  let y := (K.paint e r).mask * P.high t
  rw [mul_assoc (K.paint e r).mask, comm, ← mul_assoc (K.paint e r).mask,
    ← mul_assoc, ← sub_eq_zero, ← sub_mul]
  ext m n : 1
  rw [LM.entry_mul_diagonal,LM.entry_zero]
  let x := (H * y - y).entry m n
  change x * E = 0
  have reg (s) : G.reg s ≤ good S := fun z hz U ↦ (sig.central U _ z hz).symm
  have hx : x ∈ good S := by
    let D : Window G (End X) := ⟨⟨good S,AddMonoidHom.id _,rfl,fun _ _ => rfl⟩,reg⟩
    have d : D.Sound := fun P i j t => ⟨safe P i j t,rfl⟩
    have z := (d.mask_colors K e r).mul (d.along_high P t)
    exact (((d.along_high P _).mul z).sub z m n).1
  by_contra hn
  obtain ⟨a,ha,C',_,_,_,_,Y,g,ne⟩ := exists_germ S hx hr hR hn
  let D : Window G (End Y) := ⟨g.change,reg⟩
  have hk' : ((p:ℕ) : End Y) = 0 := by
    rw [← nsmul_one, ← g.one, ← map_nsmul, nsmul_one,hk,map_zero]
  obtain ⟨total',gain⟩ := criterion hk' (G := D.grid)
  have d : D.Sound := D.sound total total' safe
  have ap : Approves p (d.weft W) (D.frame P) (phase p a) := by
    intro Z b hp
    rw [← (d.probe W P Z).2]
    exact g.approves (sig.reads P Z) (sig.open_prediction P Z b) hp
  have l : Loss (D.frame P) _ _ :=
    gain large e (d.tune tune) (d.colors K) hr ha.1 ha.2 ap
  apply ne
  have z := (d.mask_colors K e r).mul (d.along_high P t)
  exact (((d.along_high P _).mul z).sub z m n).2.trans
    (by rw [l t, sub_self, LM.entry_zero])

end Band

end BSDSpec.Timepiece.Comb

end OAI.NumberTheory.BirchSwinnertonDyer
