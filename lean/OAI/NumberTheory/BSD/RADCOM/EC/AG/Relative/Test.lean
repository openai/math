module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Basis
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Split
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Sigma
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Exact

/-! Testing split bundle morphisms at FiberPt's. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable {X Y T : Space A}
variable {m : Type} [Fintype m] [DecidableEq m]
variable {ι κ : Type}
variable {U : Type} [CommRing U]

open Function

lemma FiberPt.of_now {R} (x : Y R) :
    (of x).now = (Fn.eval x).toRingHom := by
  induction R, x using induction_point with
  | step R φ y =>
    let q : FiberPt Y R := ⟨φ,y⟩
    exact congrArg now (of_value q)

variable {n : Type} [Fintype n] [DecidableEq n]
variable {F : Type} [Field F]

namespace Mat

lemma splitMono_col {a : Matrix n m F}
    (h : Injective fun x : Matrix m Unit F => a * x) : SplitMono a :=
  splitMono_iff_injective.mpr fun x y e =>
    have k : Matrix.of (fun i _ => x i) = (Matrix.of (fun i _ => y i) : Matrix m Unit F) :=
      h (Matrix.ext fun i _ => congrFun e i)
    funext fun i => Matrix.ext_iff.mpr k i ()

lemma splitEpi_col {a : Matrix n m F}
    (h : Surjective fun x : Matrix m Unit F => a * x) : SplitEpi a := by
  refine splitEpi_iff_surjective.mpr fun y => ?_
  obtain ⟨x,e⟩ := h (Matrix.of fun i _ => y i)
  exact ⟨fun i => x i (), funext fun i => Matrix.ext_iff.mpr e i ()⟩

end Mat

variable {V : Bundle Y m} {W : Bundle Y n}

namespace Bundle

variable {a : Matrix n m Y.Fn}

lemma splitMono_fiber (ha : a ∈ V.hom W)
    (h : ∀ {F} [Field F] (q : FiberPt Y F),
      Injective fun x : Matrix m Unit F => a.map q.now * x) :
    Mat.SplitMono a := by
  refine splitMono_of_field ha fun _ _ _ y => ?_
  have k := Mat.splitMono_col (h (.of y))
  rwa [FiberPt.of_now] at k

lemma splitEpi_fiber (ha : a ∈ V.hom W)
    (h : ∀ {F} [Field F] (q : FiberPt Y F),
      Surjective fun x : Matrix m Unit F => a.map q.now * x) :
    Mat.SplitEpi a := by
  refine splitEpi_of_field ha fun _ _ _ y => ?_
  have k := Mat.splitEpi_col (h (.of y))
  rwa [FiberPt.of_now] at k

lemma splitMono_fam (ha : a ∈ V.hom W)
    (h : ∀ {F} [Field F] (q : FiberPt Y F), Injective ((famMap ha).app q)) :
    Mat.SplitMono a := by
  refine splitMono_fiber ha fun q x y e => ?_
  obtain ⟨x,rfl⟩ := (V.coords q).surjective x
  obtain ⟨y,rfl⟩ := (V.coords q).surjective y
  dsimp only at e
  rw [← coords_map q ha, ← coords_map q ha] at e
  exact congrArg _ (h q ((W.coords q).injective e))

lemma splitEpi_fam (ha : a ∈ V.hom W)
    (h : ∀ {F} [Field F] (q : FiberPt Y F), Surjective ((famMap ha).app q)) :
    Mat.SplitEpi a := by
  refine splitEpi_fiber ha fun q y => ?_
  obtain ⟨y,rfl⟩ := (W.coords q).surjective y
  obtain ⟨x,rfl⟩ := h q y
  exact ⟨_, (coords_map q ha x).symm⟩

end Bundle

namespace RelRow

/-- Evaluate a row matrix at a list of fixed samples. -/
def sampled (e : Matrix Unit m (T.prod Y).Fn) (x : n → (pt A ⟶ T)) :
    Matrix n m Y.Fn :=
  Matrix.of fun i => (e.map ((Y.toPt ≫ x i).pair (𝟙 _)).comap) ()

variable {L : Line (T.prod Y)} {e : Matrix Unit m (T.prod Y).Fn}
variable (h : RelRow L V e) (x : n → (pt A ⟶ T))

omit [Fintype n] [DecidableEq n] in
lemma sampled_eval [IsLocalRing R] (q : FiberPt Y R) (c : Matrix m Unit R) (i : n) :
    (h.fiberEquiv q c).val (value ((x i).base q.φ)) =
      ((sampled e x).map q.now * c) i () :=
  h.fiberEquiv_eval q c _

include h

private lemma sampled_mem :
    sampled e x ∈ V.hom (Bundle.lines (fun i => L.pull ((Y.toPt ≫ x i).pair (𝟙 _)))) :=
  Bundle.mem_lines_right.mpr fun i =>
    (Bundle.comap_mem ((Y.toPt ≫ x i).pair (𝟙 _)) h.mem : _)

omit [DecidableEq n] in
lemma sampled_mono (hinj : ∀ {F} [Field F] (q : FiberPt Y F),
    Injective fun s : (q.fiber L).sects => fun i => s.val (value ((x i).base q.φ))) :
    Mat.SplitMono (sampled e x) := by
  classical
  refine Bundle.splitMono_fiber (sampled_mem h x) fun q a b hab =>
    (h.fiberEquiv q).injective (hinj q (funext fun i => ?_))
  exact (sampled_eval h x q a i).trans ((Matrix.ext_iff.mpr hab i ()).trans
    (sampled_eval h x q b i).symm)

lemma sampled_epi (hsurj : ∀ {F} [Field F] (q : FiberPt Y F),
    Surjective fun s : (q.fiber L).sects => fun i => s.val (value ((x i).base q.φ))) :
    Mat.SplitEpi (sampled e x) := by
  refine Bundle.splitEpi_fiber (sampled_mem h x) fun q y => ?_
  obtain ⟨s,hs⟩ := hsurj q (fun i => y i ())
  obtain ⟨c,rfl⟩ := (h.fiberEquiv q).surjective s
  exact ⟨c, Matrix.ext fun i _ => (sampled_eval h x q c i).symm.trans (congrFun hs i)⟩

end RelRow
end OAI.NumberTheory.BSD.RADCOM.AG
