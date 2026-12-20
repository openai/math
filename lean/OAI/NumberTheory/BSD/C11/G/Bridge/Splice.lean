module

public import OAI.NumberTheory.BSD.C09.Chart.PiWindow
public import OAI.NumberTheory.BSD.Cat.Diag
import OAI.NumberTheory.BSD.Cat.Form.ChartCancel
import OAI.NumberTheory.BSD.Cat.Exact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.G
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Chart

variable {C : Stage} {P : Palette C} {ι : Type} [Fintype ι]

/-- `x` is presented as the sum of the ranges of the projections `p i`. -/
structure Splice (P : Palette C) (x : P.Expr)
    (a : ι → P.Expr) (p : (i : ι) → P.obj (a i) ⟶ₒ P.obj (a i)) where
  read (i : ι) : P.obj x ⟶ₒ P.obj (a i)
  write (i : ι) : P.obj (a i) ⟶ₒ P.obj x
  same (i : ι) (v) : read i (write i v) = p i v
  off {i j : ι} : i ≠ j → ∀ v, read i (write j v) = 0
  total (v) : ∑ i, write i (read i v) = v

namespace Splice

variable {x y z : P.Expr} {a b c : ι → P.Expr}
  {p : (i : ι) → P.obj (a i) ⟶ₒ P.obj (a i)}
  {q : (i : ι) → P.obj (b i) ⟶ₒ P.obj (b i)}
  {r : (i : ι) → P.obj (c i) ⟶ₒ P.obj (c i)}
  (S : Splice P x a p) (T : Splice P y b q) (U : Splice P z c r)

lemma read_sum (v : (i : ι) → P.obj (a i)) (i : ι) :
    S.read i (∑ j, S.write j (v j)) = p i (v i) := by
  rw [map_sum, Finset.sum_eq_single i, S.same]
  · exact fun j _ h => S.off (Ne.symm h) _
  · simp

@[simp] lemma mul_read (i : ι) (v) :
    p i (S.read i v) = S.read i v := by
  simpa [S.total] using (S.read_sum (fun j => S.read j v) i).symm

lemma read_ext {v w} (h : ∀ i, S.read i v = S.read i w) : v = w := by
  rw [← S.total v, ← S.total w]
  simp_rw [h]

include S in
lemma mul_mul (i : ι) (v) :
    p i (p i v) = p i v := by
  rw [← S.same i v, S.mul_read]

@[simp] lemma write_mul (i : ι) (v) :
    S.write i (p i v) = S.write i v := by
  apply S.read_ext
  intro j
  rcases eq_or_ne j i with rfl | h
  · rw [S.same,S.same,S.mul_mul]
  · rw [S.off h,S.off h]

def map (f : (i : ι) → P.obj (a i) ⟶ₒ P.obj (b i)) : P.obj x ⟶ₒ P.obj y :=
  ∑ i, (T.write i).comp ((f i).comp (S.read i))

/-- Arrow `g` is pieced from `f i`. Both read and write compatibility
(equivalently, the components intertwine the projections and `g` acts
componentwise). -/
structure Glued (f : (i : ι) → P.obj (a i) ⟶ₒ P.obj (b i))
    (g : P.obj x ⟶ₒ P.obj y) : Prop where
  read (i) (v) : T.read i (g v) = f i (S.read i v)
  write (i) (v) : g (S.write i v) = T.write i (f i v)

variable {f : (i : ι) → P.obj (a i) ⟶ₒ P.obj (b i)}
  {g : P.obj x ⟶ₒ P.obj y}

lemma map_glued (h : ∀ i, (f i).comp (p i) = (q i).comp (f i)) :
    S.Glued T f (S.map T f) := by
  have hf i v : f i (p i v) = q i (f i v) :=
    congrArg (fun g => g v) (h i)
  constructor
  · intro i v
    simp only [map,Hom.sum_apply,Hom.comp_apply,T.read_sum,← hf,S.mul_read]
  · intro i v
    simp only [map,Hom.sum_apply,Hom.comp_apply]
    rw [Finset.sum_eq_single i,S.same,hf,T.write_mul]
    · intro j _ hji
      simp [S.off hji]
    · simp

namespace Glued

variable {S T U}

lemma comm (h : S.Glued T f g) (i) (v) :
    f i (p i v) = q i (f i v) := by
  rw [← S.same,← h.read,h.write,T.same]

lemma eq_map (h : S.Glued T f g) : g = S.map T f := by
  ext v
  simp only [map,Hom.sum_apply,Hom.comp_apply,← h.read,T.total]

lemma unique (h : S.Glued T f g)
    {f' : (i : ι) → P.obj (a i) ⟶ₒ P.obj (b i)}
    {g' : P.obj x ⟶ₒ P.obj y} (h' : S.Glued T f' g')
    (hf : ∀ i, f i = f' i) : g = g' := by
  rw [h.eq_map, h'.eq_map, funext hf]

lemma comp
    {f' : (i : ι) → P.obj (b i) ⟶ₒ P.obj (c i)}
    {g' : P.obj y ⟶ₒ P.obj z} (h' : T.Glued U f' g') (h : S.Glued T f g) :
    S.Glued U (fun i => (f' i).comp (f i)) (g'.comp g) := by
  constructor
  · simp [h'.read, h.read]
  · simp [h.write, h'.write]

lemma mem_range (h : S.Glued T f g) (v) :
    v ∈ g.range ↔ ∀ i, T.read i v ∈ (f i).range := by
  simp only [Hom.mem_range]
  constructor
  · rintro ⟨w,rfl⟩ i
    exact ⟨_,(h.read i w).symm⟩
  · intro hv
    choose w hw using hv
    exact ⟨∑ i, S.write i (w i), by simp [h.write, hw,T.total]⟩

lemma mem_ker (h : S.Glued T f g) (v) :
    v ∈ g.ker ↔ ∀ i, S.read i v ∈ (f i).ker := by
  simp only [Hom.mem_ker, ← h.read]
  exact ⟨fun hv i => by simp [hv], fun hv => T.read_ext fun i => by simp [hv]⟩

end Glued

/-- Ambient object spliced using a complete system of projectors. -/
def diag (x : P.Expr) {p : ι → P.obj x ⟶ₒ P.obj x} (hp : Diag p) :
    Splice P x (fun _ => x) p where
  read := p
  write := p
  same i v := congrArg (fun f => f v) (hp.idem i)
  off h v := congrArg (fun f => f v) (hp.orth h)
  total v := by
    change ∑ i, (p i * p i) v = v
    simp_rw [hp.idem]
    rw [← Hom.sum_apply, hp.sum_univ]
    rfl

lemma glued_diag {p : ι → P.obj x ⟶ₒ P.obj x} (hp : Diag p)
    {q : ι → P.obj y ⟶ₒ P.obj y} (hq : Diag q)
    (h : ∀ i, g.comp (p i) = (q i).comp g) :
    (diag x hp).Glued (diag y hq) (fun _ => g) g where
  read i v := congrArg (fun f => f v) (h i).symm
  write i v := congrArg (fun f => f v) (h i)

variable [C.Full]

structure Valid (D : Chart P) : Prop where
  read (i) : D.Integral x (a i) (S.read i)
  write (i) : D.Integral (a i) x (S.write i)

variable {D : Chart P}

lemma valid_diag {p : ι → P.obj x ⟶ₒ P.obj x} (hp : Diag p)
    (h : ∀ i, D.Integral x x (p i)) : (diag x hp).Valid D :=
  ⟨h,h⟩

variable {S T}

lemma Glued.integral (h : S.Glued T f g) (hs : S.Valid D) (ht : T.Valid D)
    (hf : ∀ i, D.Integral (a i) (b i) (f i)) :
    D.Integral x y g := by
  rw [h.eq_map]
  exact integral_sum (fun i _ => (ht.write i).comp ((hf i).comp (hs.read i)))

/-- We can test arrows by taking direct sums. -/
private theorem Valid.pi (h : S.Valid D) :
    ∃ z e, D.IsPi z a e ∧
      (∃ r, D.SatMono x z r ∧ ∀ v, e (r v) = fun i => S.read i v) ∧
      (∃ w, D.StrictEpi z x w ∧ ∀ v, w v = ∑ i, S.write i (e v i)) := by
  obtain ⟨z,e,he⟩ : ∃ z e, D.IsPi z a e := by
    cases isEmpty_or_nonempty ι
    · let e : P.obj x ≅ₒ C.pi (fun i => P.obj (a i)) :=
        ⟨0, fun _ _ _ => S.read_ext isEmptyElim, fun _ => ⟨0,funext isEmptyElim⟩⟩
      exact ⟨x,e, isEmptyElim, fun {_} => isEmptyElim⟩
    · obtain ⟨z,e,he⟩ := P.exists_isPi a
      exact ⟨z,e,he D⟩
  let r := e.symm.hom.comp (Hom.pi S.read)
  let w := ∑ i, (S.write i).comp ((Obj.eval _ i).comp e.hom)
  have rr v : e (r v) = fun i => S.read i v := e.apply_symm_apply _
  have ww v : w v = ∑ i, S.write i (e v i) := Hom.sum_apply ..
  have eq : w.comp r = (P.obj x).id := by
    ext v
    rw [Hom.comp_apply,ww,rr,S.total]
    rfl
  have hr : D.Integral x z r := by
    rw [he.integral_into]
    intro i
    convert h.read i using 1
    ext v
    exact congrFun (rr v) i
  have hw : D.Integral z x w :=
    integral_sum fun i _ => (h.write i).comp (he.eval i)
  exact ⟨z,e,he, ⟨r,hr.satMono_of_split hw eq,rr⟩,w,hw.strictEpi_of_split hr eq,ww⟩

lemma Glued.satMono (h : S.Glued T f g) (hs : S.Valid D) (ht : T.Valid D)
    (hf : ∀ i, D.SatMono (a i) (b i) (f i)) :
    D.SatMono x y g := by
  obtain ⟨z,e,he,⟨r,hr,rr⟩,_⟩ := hs.pi
  obtain ⟨z',e',he',⟨r',hr',rr'⟩,_⟩ := ht.pi
  let k := e'.symm.hom.comp ((Hom.piMap f).comp e.hom)
  have hk v : e' (k v) = fun i => f i (e v i) := e'.apply_symm_apply _
  have eq : r'.comp g = k.comp r := by
    ext v
    apply e'.injective
    rw [Hom.comp_apply,Hom.comp_apply,rr',hk,rr]
    exact funext fun i => h.read i v
  refine SatMono.of_comp ?_ hr'.integral (h.integral hs ht fun i => (hf i).integral)
  rw [eq]
  exact (he.satMono_pi he' (fun v => congrFun (hk v)) hf).comp hr

lemma Glued.strictEpi (h : S.Glued T f g) (hs : S.Valid D) (ht : T.Valid D)
    (hf : ∀ i, D.StrictEpi (a i) (b i) (f i)) :
    D.StrictEpi x y g := by
  obtain ⟨z,e,he,_,w,hw,ww⟩ := hs.pi
  obtain ⟨z',e',he',_,w',hw',ww'⟩ := ht.pi
  let k := e'.symm.hom.comp ((Hom.piMap f).comp e.hom)
  have hk v : e' (k v) = fun i => f i (e v i) := e'.apply_symm_apply _
  have eq : g.comp w = w'.comp k := by
    ext v
    rw [Hom.comp_apply,Hom.comp_apply,ww',hk,ww,map_sum]
    exact Finset.sum_congr rfl fun i _ => h.write i _
  refine StrictEpi.of_comp ?_ (h.integral hs ht fun i => (hf i).integral) hw.integral
  rw [eq]
  exact hw'.comp (he.strictEpi_pi he' (fun v => congrFun (hk v)) hf)

end Splice
end OAI.NumberTheory.BSD.C11.G

namespace OAI.NumberTheory.BSD.C11.G.Splice
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Palette

variable {C : Stage} {P : Palette C} {ι : Type} {R : P.Domain}

/-- A family of projectors, one per color. -/
structure Parts (R : P.Domain) (ι : Type) where
  X : ι → C.Obj
  x (i : ι) : R.Win (X i)
  p (i : ι) : (X i).End
  idem (i : ι) : p i * p i = p i
  reg (i : ι) : (x i).Reg (p i).range

namespace Parts

variable (A : Parts R ι)

abbrev bit (i : ι) := (A.p i).range.sub

def bitWin (i : ι) : R.Win (A.bit i) :=
  (A.x i).sub _ (A.reg i)

variable [Fintype ι]

abbrev obj : C.Obj := C.pi A.bit

variable [C.Full] [Nonempty P.Expr]

def win : R.Win A.obj := Window.pi A.bitWin

open Classical

@[no_expose] def splice : Splice R.palette A.win.expr (fun i => (A.x i).expr) A.p where
  read i := (A.p i).range.incl.comp (Obj.eval _ i)
  write i := (Obj.single A.bit i).comp (A.p i).toRange
  same i v := by
    change (A.p i).range.incl (Obj.single A.bit i _ i) = _
    rw [single_apply_same]
    rfl
  off {i j} h v := by
    change (A.p i).range.incl (Obj.single A.bit j _ i) = _
    rw [single_apply_of_ne h,map_zero]
  total v := by
    refine Eq.trans ?_ (sum_single (A := A.bit) v)
    refine Finset.sum_congr rfl fun i _ => congrArg (Obj.single A.bit i) ?_
    suffices ∀ w, (A.p i).toRange ((A.p i).range.incl w) = w from this _
    intro w
    obtain ⟨u,rfl⟩ := (A.p i).toRange_surjective w
    apply (A.p i).range.incl_injective
    exact DFunLike.congr_fun (A.idem i) u

lemma isPi (D : Chart P) (h : R ≤ D.domain) :
    (D.windows h).IsPi A.win.expr (fun i => (A.bitWin i).expr) (.refl _) :=
  D.isPi_windowPi h A.bitWin

lemma valid {D : Chart P} {h : R ≤ D.domain}
    (hp : ∀ i, (D.windows h).Integral (A.x i).expr (A.x i).expr (A.p i)) :
    A.splice.Valid (D.windows h) := by
  have hb i : (D.windows h).SatMono (A.bitWin i).expr (A.x i).expr (A.p i).range.incl :=
    D.satMono_sub h (A.x i) _ (A.reg i)
  constructor
  · intro i
    exact (hb i).integral.comp ((A.isPi D h).eval i)
  · intro i
    have hs := (A.isPi D h).single i
    rw [Iso.symm_refl] at hs
    have hr : (D.windows h).Integral (A.x i).expr (A.bitWin i).expr (A.p i).toRange :=
      (hb i).integral_comp.mp (hp i)
    exact hs.comp hr

end Parts
end OAI.NumberTheory.BSD.C11.G.Splice
