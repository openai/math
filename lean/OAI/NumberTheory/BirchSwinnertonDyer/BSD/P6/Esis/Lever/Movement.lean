module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Glass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Jewel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Fount.Fount
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.Merge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup

/-!
# The wheel and line sieve together
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever

open CategoryTheory Plate Common Garden Spray Polar Edge
open scoped Common.Analytic

variable {D L ℓ : ℕ} [Tall D] [Tall L] [Fact ℓ.Prime] {E : EC ℚ}
variable {d : D ∣ L} {φ : PoseD D E} {ψ : PoseD L E}

private lemma flow {i} {J : Type} [Fintype J] {C : J → Crowd L D}
    {s : ∀ j, Stamp d ℓ i (C j)} {a} (h : Rolls s φ ψ a)
    {R : Type} [CommRing R] {t} (x : (vine D t).B here R) :
    ∑ j, pour ψ t R (((s j).hom t).B here R x) =
      (((ℓ : R)^i)^t * a) • pour φ t R x := by
  obtain ⟨n,H⟩ := h.all t
  rw [show ((ℓ:R)^i)^t * a = ((((ℓ:ℤ)^i)^t*a : ℤ) : R) by push_cast; rfl,
    Int.cast_smul_eq_zsmul]
  exact Scene.Feeds.pour_merge (E := E.pt here) (ψ.feedsHigh t here) (φ.feedsHigh t here)
    (fun j ↦ ((s j).hom t).hol_pt here)
    (fun j y ↦ by
      obtain ⟨_,hk⟩ := (s j).locally (t := t) y
      exact ⟨_,hk,((s j).hom t).hol_pt here y⟩)
    ⟨n,fun x ↦ ⟨(H x).card,(H x).pos.ne'⟩⟩ (fun x ↦ (H x).payload) x

variable (m : L = D*ℓ) (d : D ∣ L) (e : ℓ ∣ L) (h : down d 0 ≫ φ.f = ψ.f)
include m h

lemma full_pour {R : Type} [CommRing R] {t} (x : (vine D t).B here R) :
    pour ψ t R (((full m d e).hom t).B here R x) =
      (sheet d : R) • pour φ t R x := by
  simpa using flow (full_rolls m d e h) x

theorem movement_bad (bad : ℓ ∣ D) (a : ℤ) (t : ℕ) :
    Nonempty (Device d ℓ e t φ ψ a) := by
  exact ⟨{
    J := Unit
    i := fun _ ↦ 0
    k := fun _ ↦ 1
    clump := fun _ ↦ batch d e none
    hom := fun _ ↦ (full m d e).hom t
    tune := fun _ ↦ (full m d e).tune
    red hx := ((mem_batch ..).mp hx).1
    incidence P Q hp hq _ _ f := by
      simpa [batch_none] using incidence_all m d bad hp hq f
    wheel v x := by
      simpa [factor,bad] using full_pour m d e h x
  }⟩

variable (c : ℓ.Coprime D)
  (line : ∀ j : Link ℓ, Stamp d ℓ 1 (batch d e (some (some j))))

omit h
private def pieces (m : L = D*ℓ) (c : ℓ.Coprime D)
    (line : ∀ j : Link ℓ, Stamp d ℓ 1 (batch d e (some (some j)))) :
    ∀ i, Stamp d ℓ (codim i) (batch d e i)
  | none => full m d e
  | some none => dotter m d e c
  | some (some j) => line j

include h c

theorem movement_good {a} (eig : Eigen φ ℓ a)
    (roll : Rolls line φ ψ ((sheet d:ℤ)*a)) (t : ℕ) :
    Nonempty (Device d ℓ e t φ ψ a) := by
  refine ⟨{
    J := Rung ℓ
    i := codim
    k := mult
    clump := batch d e
    hom := fun i ↦ (pieces d e m c line i).hom t
    tune := fun i ↦ (pieces d e m c line i).tune
    red hx := ((mem_batch ..).mp hx).1
    incidence _ _ hp hq _ _ f := incidence m d hp hq f
    wheel := ?_
  }⟩
  intro R _ v x
  have good := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mp c
  have dot := flow (dotter_rolls m d e h c eig) x
  rw [Fintype.sum_unique] at dot
  rw [factor,_root_.ite_eq_right good,Fintype.sum_option,Fintype.sum_option]
  simp only [pieces,mult,codim]
  rw [full_pour m d e h,dot,← Finset.smul_sum,flow roll]
  simp only [smul_smul, ← add_smul]
  congr 1
  push_cast
  rw [← pow_mul (ℓ:R) 2, Nat.mul_comm 2, pow_mul]
  ring

theorem movement_line {a} (eig : Eigen φ ℓ a)
    (arrow : ∀ j t, ∃ g : vine L t ⟶ vine D t,
      ∀ M, Ready j (redLabel e M) → ∀ z, High z → ∀ x,
        g.hom.app here (ch here M z x) =
          ch here (rim d ℓ M) (ℓ*z) (pinch 1 ℓ ∘ x))
    (t : ℕ) :
    Nonempty (Device d ℓ e t φ ψ a) := by
  choose g map using arrow
  let s (j : Link ℓ) : Stamp d ℓ 1 (batch d e (some (some j))) := {
    hom := g j
    a := ℓ
    b := 1
    r := 1
    s := ℓ
    ar := (mul_one _).symm
    bs := (one_mul _).symm
    ba := by simp
    good := fun M ↦ Ready j (redLabel e M)
    adapt M := by simpa only [redLabel_tag] using adapt_ready _ j
    color := rim d ℓ
    det M := by
      have eq : redLabel d M = rim d ℓ M * blade D ℓ := (div_mul_cancel _ _).symm
      rw [eq,Units.val_mul,Matrix.det_mul,val_blade c]
      simp [Matrix.det_fin_two,mul_comm]
    map r z hz x := by simpa using map j _ _ r z hz x
    split r := split_link m d e c j _ r
  }
  refine movement_good m d e h c s eig ?_ t
  apply rolls_link s _ h c eig (e:=e)
  intro j M r z hz
  change (g j 0).hom.app here (ch here M z 0) = _
  rw [map _ _ _ r _ hz,ch_root]


open _root_.Matrix Matrix BSD.Modular.Auto

omit m h c [Tall D] [Tall L] in
private lemma redDiag (d : D ∣ L) (u : (ZMod L)ˣ) :
    redLabel d (GL2.diag 1 u).gl = (GL2.diag 1 (ZMod.unitsMap d u)).gl := by
  have eq := GL2.map_diag (ZMod.castHom d (ZMod D)) 1 u
  rw [map_one] at eq
  exact congrArg GL2.gl eq

omit m h [Tall D] [Fact ℓ.Prime] in
private lemma slides (u : (ZMod D)ˣ) : Commute (GL2.diag 1 u).gl (blade D ℓ) := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,val_blade c]
  change !![(1:ZMod D),0; 0,u] * _ = _ * !![(1:ZMod D),0; 0,u]
  ext i j; simp only [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

omit c
theorem gearsProof (a : ℤ) (ha : ¬ ℓ ∣ D → Eigen φ ℓ a) (t) :
    Nonempty (Device d ℓ e t φ ψ a) := by
  by_cases bad : ℓ ∣ D
  · exact movement_bad m d e h bad a t
  have c := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr bad
  refine movement_line m d e h c (ha bad) ?_ t
  intro j k
  let f : Fount L D ℓ := {
    good := fun M ↦ Ready j (redLabel e M)
    d := rim d ℓ
    T := pinch 1 ℓ
    probe := batch d e (some (some j))
    pos := NeZero.pos ℓ
    dvd := d
    per z _ w := pinch_pair ..
    fiber M r P x := (split_link m d e c j M r P x).symm
    adapt M := by simpa only [redLabel_tag] using adapt_ready _ j
    orbit M γ r r' := by
      rw [redLabel_tag,r.tag] at r'
      obtain ⟨δ,p⟩ := send r'
      exact ⟨δ,p.change c d M,p.transform⟩
    twist M r u := by
      rw [map_mul,r.mul,redDiag]
      refine ⟨rfl,?_⟩
      rw [rim,rim,map_mul,redDiag,div_eq_mul_inv,div_eq_mul_inv,mul_assoc,
        (slides c _).inv_right.eq,mul_assoc]
  }
  obtain ⟨g,hg⟩ := f.arrow k
  exact ⟨g,hg here⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever
