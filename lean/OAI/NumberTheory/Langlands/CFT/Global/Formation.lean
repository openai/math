module

public import OAI.NumberTheory.Langlands.CFT.GlobalAPI
public import OAI.NumberTheory.Langlands.CFT.BrauerAPI
public import OAI.NumberTheory.Langlands.CFT.World
public import OAI.NumberTheory.Langlands.PNT.IndexBound.Index
import OAI.NumberTheory.Langlands.CFT.Global.Seeds
import OAI.NumberTheory.Langlands.CFT.Global.Fund

/-! Global formation from the seeds; summing Spot profiles. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Langlands

open Function

variable [LocalFormation]
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {f : K →+* L}

/-- Any nontrivial entry of the profile can be realized in isolation
in an extension, with its image in class cohomology marked accordingly. -/
private theorem higher (hb : system.Bound) (hf : f.IsGalois)
    {v : Place K} {w : Place L} (h : w.restrict f = v)
    (z : H2 (ideleAct f)) (hne : profile hf h z ≠ 1) :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N)
      (u : K →+* N) (j : L →+* N) (hu : u.IsGalois),
      j.comp f = u.comp (.id _) ∧
      ∃ b, Spot hu v (profile hf h z) b ∧ Seed (toClass u b) (profile hf h z) := by
  cases v with
  | finite v =>
    obtain ⟨ℓ,hℓ,_,hv,ho⟩ := fine_exists K K (profile hf h z) v.one_lt_q v.p.val
    have hp : v.p ≠ ℓ := fun e => hv.ne (congrArg Subtype.val e)
    obtain ⟨M,_,_,r,hr,_⟩ := cyclo K ℓ
    obtain ⟨N,_,_,u,j,k,hu,ej,_⟩ := common f r
    obtain ⟨b,hb,hm⟩ := finite_spot hu (hr.map k) v hp ho
    exact ⟨_,_,_,_,_,_,ej,b,hb,_,hℓ,hm⟩
  | infinite v =>
    obtain ⟨hx,hv⟩ := arch_profile hf v h z hne
    obtain ⟨ℓ,hℓ,_,ht,_⟩ := fine_exists K K (profile hf h z) (q := 2) (by decide) 2
    obtain ⟨M,_,_,r,hr,_⟩ := cyclo K ℓ
    obtain ⟨N,_,_,u,j,k,hu,ej,_⟩ := common f r
    obtain ⟨b,hb,hm⟩ := arch_spot hu hb hℓ.surj (hr.map k) ht v hv hx
    exact ⟨_,_,_,_,_,_,ej,b,hb,_,hℓ,hm⟩

variable (D : system.WithSeeds rel)

private def family (D : system.WithSeeds rel) : GlobalInvFamily :=
  fun f => D.I (emb f)

private theorem family_res (hb : system.Bound) (hf : f.IsGalois)
    {K' L' : Type} [Field K'] [NumberField K'] [Field L'] [NumberField L']
    {g : K' →+* L'} (hg : g.IsGalois)
    (i : K →+* K') (j : L →+* L') (sq : j.comp f = g.comp i) (x) :
    family D g (classRes hf g i j sq x) = family D f x ^ i.degree :=
  D.res (f := emb f) (g := emb g) (seeds hb) hf hg (emb i) (emb j) (World.Emb.ext sq) x

private theorem sum_aux (hb : system.Bound) (s : Finset (Place K))
    (hf : f.IsGalois) (w : Place K → Place L) (h : ∀ v, (w v).restrict f = v)
    (z) (hz : ∀ v ∉ s, profile hf (h v) z = 1) :
    family D f (toClass f z) = ∏ v ∈ s, profile hf (h v) z := by
  classical
  induction s using Finset.induction generalizing L with
  | empty =>
    have e : z = 1 := profile_ext hf _ _ fun v => ⟨_,h v,
      (hz v (by simp)).trans (map_one _).symm⟩
    rw [e, map_one, map_one, Finset.prod_empty]
  | @insert v s hv ih =>
    rw [Finset.prod_insert hv]
    by_cases he : profile hf (h v) z = 1
    · rw [he, one_mul]
      refine ih hf w h z (fun a ha => ?_)
      rcases eq_or_ne a v with rfl|hne
      · exact he
      · exact hz a (by simp [hne,ha])
    obtain ⟨N,_,_,u,j,hu,ej,b,hb',hm⟩ := higher hb hf (h v) z he
    choose t ht using fun a => Place.restrict_surjective j (w a)
    dsimp only at ht
    have h' a : (t a).restrict u = a := by
      rw [← show j.comp f = u from ej, Place.restrict_comp, ht, h]
    let y := ideleRes hf u _ _ ej z
    have e a : profile hu (h' a) y = profile hf (h a) z :=
      profile_infl hf _ hu j ej (ht a) _ z
    have away (a) (ha : a ≠ v) :
        profile hu (h' a) (y / b) = profile hf (h a) z := by
      rw [map_div, hb'.away ha, div_one, e]
    have hy : ∀ a ∉ s, profile hu (h' a) (y / b) = 1 := by
      intro a ha
      rcases eq_or_ne a v with rfl|hne
      · rw [map_div, e, hb'.here, div_eq_one]
      · rw [away _ hne]
        exact hz _ (by simp [hne,ha])
    calc
      _ = family D u (toClass u y) := by
        rw [toClass_res, family_res D hb hf hu, RingHom.degree_id, pow_one]
      _ = family D u (toClass u b) * family D u (toClass u (y/b)) := by
        rw [← map_mul, ← map_mul, mul_div_cancel]
      _ = _ := congrArg₂ _ (D.of_seed (f := emb u) hu hm) ((ih hu t h' _ hy).trans
        (Finset.prod_congr rfl (fun a ha => away a (ne_of_mem_of_not_mem ha hv))))

private theorem laws (hb : system.Bound) : GlobalInvLaws (family D) where
  isInvariant {K L _ _ _ _ f} hf := D.invariant (f := emb f) hf
  res hf _ hg i j sq x := family_res D hb hf hg i j sq x
  sum hf w h z := by
    change _ = ∏ᶠ v, profile hf (h v) z
    have fin : {v | profile hf (h v) z ≠ 1}.Finite := profile_finite hf w h z
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := fin.toFinset)
      (fun _ hv => fin.mem_toFinset.mpr hv)]
    exact sum_aux D hb _ hf w h z (by simp)

private theorem of_bound (hb : system.Bound) : GlobalFormation := by
  obtain ⟨D⟩ := (seeds hb).exists_withSeeds hb
  have h := globalInvLaws_of_exists ⟨_,laws D hb⟩
  exact ⟨fun hf => (hb (emb _) hf).vanH1, h, fun hf _ _ hw => matches_local hf hw h⟩

public theorem formation [PNT.IndexBound] (hpw : Local.PowerLaw) : GlobalFormation :=
  of_bound (bound hpw)

omit [LocalFormation] in
private theorem loc_br (hf : f.IsGalois) {w : Place L} {v : Place K}
    (h : w.restrict f = v) (x) : ideleLoc hf h (brIdele f x) = brLoc hf h x := by
  unfold ideleLoc brIdele brLoc brRes
  rw [H2.map_comp]
  rfl

public theorem injection [GlobalFormation] : BrauerInjection where
  eq_one hf w h x hx := by
    apply brIdele_injective (GlobalFormation.vanH1 hf)
    refine detect hf w h _ _ fun v => ?_
    rw [map_one, map_one, loc_br, hx]
  finite hf w h x := by
    change ∀ᶠ v in Filter.cofinite, brLoc hf (h v) x = 1
    filter_upwards [profile_finite hf w h (brIdele _ x)] with v hv
    rw [← map_one (profile hf (h v)), profile_eq, loc_br, map_one] at hv
    exact hv

omit [LocalFormation] in
public theorem brauer [GlobalFormation] : BrauerSum where
  eq_one hf w h x := by
    have he := GlobalFormation.laws.sum hf w h (brIdele _ x)
    simpa only [toClass_brIdele, map_one, loc_br] using he.symm

end OAI.NumberTheory.Langlands.CFT.Global
