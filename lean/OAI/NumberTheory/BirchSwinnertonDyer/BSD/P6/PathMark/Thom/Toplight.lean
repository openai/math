module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Peak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Visit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Pitch

/-!
# Reading at the root
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

open CategoryTheory Dia Character

lemma Tip.factor {A : Type} [Category A] {T D : Dia A} (p : Tip T) (t : Tip D)
    (f : T ⟶ᵈ D) (q : ℤ) (h : t.coda.fetch f = q • p.coda) :
    ∃ g : of (T.X p.cell) ⟶ᵈ of (D.X t.cell),
      (g.mat ()).run (fun _ => (1 : ℤ)) = q ∧
      p.into ≫ᵈ f = g ≫ᵈ t.into := by
  obtain ⟨w,-,e⟩ := (f.deg p.cell).lift (Q := fun _ => True)
    (f := fun g => ⟨t.cell,g⟩) (by
      rintro ⟨i,a⟩ d
      change T.deg p.cell = D.deg i + 0 at d
      obtain rfl := t.unique i (by rw [p.deg,add_zero] at d; exact d.symm)
      exact ⟨a,trivial,rfl⟩)
  refine ⟨ofWord w, ?_, ?_⟩
  · have v : (t.coda.fetch f).val p.cell = q := by
      rw [h]
      change q • p.coda.val p.cell = q
      rw [p.val, smul_eq_mul, mul_one]
    rw [Coda.fetch_val,← e,Word.run_map] at v
    simp only [t.val] at v
    exact v
  · apply Dia.Hom.ext
    funext i
    simp [Tip.into,Dia.Hom.quick₀,Dia.Hom.quick,DMat.seq_apply,mat_ofWord,e]

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable (x : R →+* Qbar) {r : ℕ} {T : Dia (Bfun R r)} (p : Tip T)

open Hang

lemma visit_ori {u v : VI R} (f : u ⟶ v) {i : ℕ} (hu : u.rank ≤ i) (hv : v.rank ≤ i) :
    visit k a ha x (ofHom f) (ori k a ha x v i) = ori k a ha x u i := by
  have h : (pair k a ha (of u)).ι ≫ᵈ through k a ha (ofHom f) =
      (ofHom f).map (Q k a ha) ≫ᵈ (pair k a ha (of v)).ι :=
    Banner.through₀ ..
  apply forget_inj k a ha x u
  rw [forget_ori k a ha x u hu, Hang.forget, visit, ← side_post, h, side_post]
  erw [forget_ori k a ha x v hv]
  exact onQ_pull k a ha x f i

local notation "G" => VI.gl R r
local notation "T₀" => T.map G
local notation "p₀" => p.map G
local notation "N" => (2*(r:ℤ))

abbrev gleam := lower a ha x (cabin k a ha T) (torch k a ha p).eval

private lemma gleam_root :
    visit k a ha x (p₀).into (gleam k a ha x p) = ori k a ha x ⟨r⟩ r := by
  have w : p.into.map G = (p₀).into :=
    Dia.Hom.ext (funext (by rintro ⟨⟩; exact p.into_mat G))
  have v : (pair k a ha (of ⟨r⟩)).ι ≫ᵈ through k a ha (p.into.map G) =
      (p.into.map G).map (Q k a ha) ≫ᵈ (pair k a ha T₀).ι :=
    Banner.through₀ _ _
  rw [← w]
  apply forget_inj k a ha x ⟨r⟩
  rw [ori_seam k a ha x _ le_rfl, Hang.forget]
  erw [visit, ← side_post]
  rw [v, gleam, side_lower, seam_lower a ha]
  congr 1
  have h := congrArg (·.eval) (torch_vertex k a ha p)
  rw [eval_comp,eval_comp,pull_m,pull_m,eval_comp (M.of _),pull_of,q',QP.Hom.BQ_comp] at h
  rw [Dia.Hom.restrict, Dia.Hom.map_post,Dia.Hom.BQ_post]
  exact h

lemma root_read {D : Dia (VI R)} (t : Tip D) (rk : (D.X t.cell).rank = r)
    (f : T₀ ⟶ᵈ D) (q : ℤ) (n : q ≠ 0) (h : t.coda.fetch f = q • (p₀).coda)
    {z} (dz : (vista k a ha x D).Deg N z)
    (b : ℚ) (e : visit k a ha x f z = q • b • gleam k a ha x p) :
    visit k a ha x t.into z = b • ori k a ha x (D.X t.cell) r := by
  obtain ⟨g,v,w⟩ := Tip.factor p₀ t f q h
  obtain ⟨c,u⟩ := ori_span k a ha x _ ((visit k a ha x t.into).deg₀ dz)
  have m := congrArg (fun j => visit k a ha x j z) w
  rw [visit_post, visit_post, e, u, map_zsmul, map_rat_smul, map_rat_smul, gleam_root] at m
  erw [visit_consts (u := ⟨r⟩) k a ha x g (fun f => visit_ori k a ha x f le_rfl rk.le)] at m
  erw [v,
    smul_comm c q, ← sub_eq_zero, ← smul_sub, ← sub_smul, ← Int.cast_smul_eq_zsmul ℚ] at m
  obtain rfl : b = c := sub_eq_zero.mp
    ((smul_eq_zero.mp ((smul_eq_zero.mp m).resolve_left (by exact_mod_cast n))).resolve_right
      (ori_ne k a ha x _ le_rfl (Nat.le_add_right _ _)))
  exact u

lemma gleam_lift [Nontrivial R] {D : Dia (VI R)} (c : D.Coda 0)
    (rank : ∀ i, (D.X i).rank ≤ r)
    (slope : ∀ i, 2 * (r : ℤ) ≤ D.deg i + 2 * (D.X i).rank)
    (f : T₀ ⟶ᵈ D) (q : ℤ) (h : c.fetch f = q • (p₀).coda) :
    ∃ z, (vista k a ha x D).Deg N z ∧ visit k a ha x f z = q • gleam k a ha x p := by
  obtain ⟨U,g,i,J,o,s,e,w⟩ := VI.peak f rank slope
  let b : U.Coda 0 := c.fetch i
  have eqn : b.fetch g = q • p.coda :=
    (fetch_post c (g.map G) i).trans (by rw [e]; exact h)
  obtain ⟨_,t,he⟩ := photon (bulb_pure k a ha b)
  obtain ⟨z,d,v⟩ := ses_lift a ha x (Banner.ses (hyp k a ha) s)
    (tail_weight k a ha x J w r) t
  refine ⟨z,d,?_⟩
  rw [he] at v
  rw [← e,visit_post]
  change visit k a ha x i z = _ at v
  rw [v,visit,side_lower, ← pull_m, ← eval_comp,bulb_nat,eqn,bulb_smul,
    ← Int.cast_smul_eq_zsmul ℚ,eval_smul,map_rat_smul,Int.cast_smul_eq_zsmul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
