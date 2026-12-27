module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Rectify
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Send
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Gen

/-!
# Čech classes

To form `Tie.cl`, split an étale Čech 1-cocycle in degree zero
of an injective resolution. The differential of the primitive
descends to a global cycle. By `Tie.cl_zero` the class vanishes
exactly for coboundaries, and by `Tie.cl_surj` every H¹ class
arises on some cover.
-/

/-!
## Traces of Čech cocycles in resolved sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon

namespace Box
open CategoryTheory Land Plate

private lemma extend_iq {X : Land} {A B C : Box X} {j : A.raw B} {u : A.raw C}
    (h : C.Inj) (q : j.QI 0) (m : j.Monic) (c : u.Closed 0) :
    ∃ v : B.raw C, v.Closed 0 ∧ v.comp j = u := by
  have := q.iso
  obtain ⟨v,d,e⟩ := h.exists_closed (q.closed.deg_dcl.inv₀.comp c.deg_dcl)
  have b : (A.raw C).Boundary (u - v.comp j) :=
    (h.dcl_eq c.cyc (d.comp q.closed).cyc).mp (by
      rw [d.dcl_comp q.closed,e,IsIso.hom_inv_id_assoc])
  obtain ⟨t,k,r⟩ := b.lift_deg (c.deg.sub (d.comp q.closed).deg)
  obtain ⟨s,l,rfl⟩ := h.extend_deg q.closed.deg m k
  refine ⟨v + (B.raw C).d s,d.add ⟨l.d,DG.cycle_d _ _⟩,?_⟩
  rw [raw.d_comp,show (A.raw B).d j = 0 from q.cyc, raw.comp_zero,add_zero] at r
  rw [raw.add_comp,r]
  abel

lemma extend_resolution {X X' : Land} {A : Box X} {B : Box X'} {f : X' ⟶ X}
    {u : (pull f A).raw B} (c : u.Closed 0) :
    ∃ v : (pull f A.resolve).raw B.resolve, v.Closed 0 ∧
      v.comp (rp f A.embed) = B.embed.comp u :=
  extend_iq B.inj_resolve (A.qi_embed.rp f) (A.monic_embed.rp f) (B.closed_embed.comp c)

variable {X Y Z : Land} {A : Box X} {f : Y ⟶ X}

namespace Tie

/-- Compatibility of a Čech cocycle with an injective-resolution cycle.
Over the cover, a primitive for the latter has Čech coboundary the former. -/
def Traces (t : A.Tie f) (z : A.resolve.sec) : Prop :=
  ∃ s : (pull f A.resolve).sec, (pull f A.resolve).sec.Deg 0 s ∧
    δ _ _ s = map A.embed t ∧
    (pull f A.resolve).sec.d s = A.resolve.res f z

lemma d_δ_ap (s : (pull f A).sec) (g : Z ⟶ X) a b ha hb :
    (pull g A).sec.d ((δ A f s).ap g a b ha hb) =
    (δ A f ((pull f A).sec.d s)).ap g a b ha hb := by
  rw [δ_ap,δ_ap,map_sub,DG.Hom.d_apply₀,DG.Hom.d_apply₀]

lemma deg_δ {s : (pull f A).sec} {i} (d : (pull f A).sec.Deg i s) :
    (δ A f s).Degree i := fun _ _ _ _ _ => ((A.restrict _ _).deg₀ d).sub ((A.restrict _ _).deg₀ d)

lemma traces_some (h : A.RawSingle 0) (hf : Et f) (hs : Function.Surjective f)
    (t : A.Tie f) : ∃ z, t.Traces z := by
  obtain ⟨r⟩ := A.inj_resolve.rectifier 0
  have d : (map A.embed t).Degree 0 := by
    intro Z g a b ha hb; exact sec.deg_iff.mpr fun _ => h.deg_embed _ _
  obtain ⟨s,ds,e⟩ := primitive _ r d hf hs
  have c : δ A.resolve f ((pull f A.resolve).sec.d s) = 0 := by
    apply ext; intros
    rw [← d_δ_ap,e]
    exact sec.ext fun _ => h.cycle_embed _ _
  obtain ⟨z,ez⟩ := exact_res_delta hf hs c
  exact ⟨z,s,ds,e,ez.symm⟩

lemma exists_traces (h : A.RawSingle 0) {z : A.resolve.sec}
    (d : A.resolve.sec.Deg 1 z) (c : A.resolve.sec.Cycle z) :
    ∃ (Y : Land) (f : Y ⟶ X), Et f ∧ Function.Surjective f ∧ ∃ t : A.Tie f, t.Traces z := by
  obtain ⟨Y,f,hf,hs,b⟩ := h.patch (by decide) d c
  obtain ⟨s,ds,e⟩ := b.lift_deg ((A.resolve.res f).deg₀ d)
  have : ∃ t, map A.embed t = δ A.resolve f s := by
    refine lift_of_monic A.monic_embed _ ?_
    intro Z g a b ha hb
    have m := deg_δ ds g a b ha hb
    obtain ⟨u,eu⟩ := h.exists_embed_sec g m (by
      unfold DG.Cycle
      rw [d_δ_ap,e,δ_res]; rfl)
    exact ⟨u,sec.ext eu⟩
  obtain ⟨t,et⟩ := this
  exact ⟨Y,f,hf,hs,t,s,ds,et.symm,e⟩

lemma traces_δ (h : A.RawSingle 0) (s : (pull f A).sec) :
    (δ A f s).Traces 0 :=
  ⟨A.embed.send f s, sec.deg_iff.mpr (fun _ => h.deg_embed _ _),
    (map_δ _ _).symm, by rw [map_zero]; exact sec.ext fun _ => h.cycle_embed _ _⟩

namespace Traces
variable {t t' : A.Tie f} {z z' : A.resolve.sec}

lemma sub (a : t.Traces z) (b : t'.Traces z') : (t-t').Traces (z-z') := by
  obtain ⟨s,d,e,r⟩ := a
  obtain ⟨s',d',e',r'⟩ := b
  refine ⟨_,d.sub d',?_,?_⟩
  · rw [map_sub,map_sub,e,e']
  · rw [map_sub,map_sub,r,r']

lemma cycle (a : t.Traces z) (hs : Function.Surjective f) :
    A.resolve.sec.Cycle z := by
  obtain ⟨s,-,-,e⟩ := a
  apply (A.resolve.res f).cycle_of (A.resolve.injective_res_of_surjective hs)
  rw [← e]; apply DG.cycle_d

lemma deg (a : t.Traces z) (hs : Function.Surjective f) :
    A.resolve.sec.Deg 1 z := by
  obtain ⟨s,d,-,e⟩ := a
  apply (A.resolve.res f).deg_of₀ (A.resolve.injective_res_of_surjective hs)
  rw [← e]; exact d.d

lemma boundary (a : (0 : A.Tie f).Traces z) (hf : Et f) (hs : Function.Surjective f) :
    A.resolve.sec.Boundary z := by
  obtain ⟨s,-,e,r⟩ := a
  rw [map_zero] at e
  obtain ⟨b,rfl⟩ := exact_res_delta hf hs e
  exact ⟨b,A.resolve.injective_res_of_surjective hs r⟩

lemma coboundary (a : t.Traces z) (hs : Function.Surjective f)
    (h : A.RawSingle 0) (b : A.resolve.sec.Boundary z) : ∃ u, δ A f u = t := by
  obtain ⟨x,d,rfl⟩ := b.lift_deg (a.deg hs)
  obtain ⟨s,ds,e,r⟩ := a
  obtain ⟨u,eu⟩ := h.exists_embed_sec f (ds.sub ((A.resolve.res f).deg₀ d)) (by
    unfold DG.Cycle; rw [map_sub,r,DG.Hom.d_apply₀,sub_self])
  refine ⟨u,injective_map A.monic_embed ?_⟩
  rw [map_δ,show A.embed.send f u = _ from sec.ext eu,map_sub,δ_res,sub_zero,e]

variable {X' Y' : Land} {B : Box X'} {g : Y' ⟶ X'} {k : Y' ⟶ Y} {l : X' ⟶ X}
  {u : (pull l A).raw B} {v : (pull l A.resolve).raw B.resolve}

lemma natural (a : t.Traces z) (w : k ≫ f = g ≫ l) (hv : v.Closed 0)
    (e : v.comp (rp l A.embed) = B.embed.comp u) :
    (map u (base w t)).Traces (v.send (𝟙 _) (A.resolve.res l z)) := by
  obtain ⟨s,d,r,p⟩ := a
  refine ⟨v.send g (A.resolve.restrict k w s), hv.send_deg ((A.resolve.restrict k w).deg₀ d),?_,?_⟩
  · rw [← map_δ, ← base_δ w,r,base_map,map_map,e,map_map]
  · erw [hv.d_send, DG.Hom.d_apply₀ (A.resolve.restrict k w) s, p, restrict_res]
    rfl

end Traces
end Tie
end Box
end BSD.Moon

/-!
## Classes of Čech cocycles
-/

namespace BSD.Moon

namespace Box
open CategoryTheory Land Plate

variable {X Y : Land} {A : Box X}

/-- Interpret a section of a resolution as global cohomology,
defaulting to zero if it isn't a cycle. -/
def resolved (s : A.resolve.sec) : constant X ℤ ⟶ A :=
  dcl (fromInt s) ≫ inv (dcl A.embed)

theorem resolved_embed (s : A.resolve.sec) :
    resolved s ≫ dcl A.embed = dcl (fromInt s) := by
  simp [resolved]

theorem deg_resolved {s : A.resolve.sec} {n : ℤ} (d : A.resolve.sec.Deg n s) :
    Deg n (resolved s) :=
  (deg_dcl (fromInt.deg₀ d)).compR (deg_dcl_embed A).inv₀

theorem resolved_zero : resolved (A := A) 0 = 0 := by simp [resolved]

theorem resolved_sub {s t : A.resolve.sec}
    (c : A.resolve.sec.Cycle s) (d : A.resolve.sec.Cycle t) :
    resolved (s-t) = resolved s - resolved t := by
  simp [resolved,dcl_sub (fromInt.cycle c) (fromInt.cycle d),Preadditive.sub_comp]

theorem resolved_eq_zero {s : A.resolve.sec} (c : A.resolve.sec.Cycle s) :
    resolved s = 0 ↔ A.resolve.sec.Boundary s := by
  rw [← cancel_mono (dcl A.embed),resolved_embed,Limits.zero_comp,
    A.inj_resolve.dcl_eq_zero (fromInt.cycle c)]
  exact ⟨fun b => atOne_fromInt s ▸ atOne.boundary b, fromInt.boundary⟩

theorem exists_resolved {z : constant X ℤ ⟶ A} {n} (dz : Deg n z) :
    ∃ s, A.resolve.sec.Deg n s ∧ A.resolve.sec.Cycle s ∧ resolved s = z := by
  obtain ⟨u,h,e⟩ := dz.exists_rep
  exact ⟨_, atOne.deg₀ h.deg, atOne.cycle h.cyc, by
    simp [resolved,e]⟩

theorem resolved_natural {X' : Land} {B : Box X'} (l : X' ⟶ X)
    {u : (pull l A).raw B} (hu : u.Closed 0)
    {v : (pull l A.resolve).raw B.resolve} (hv : v.Closed 0)
    (e : v.comp (rp l A.embed) = B.embed.comp u)
    {s : A.resolve.sec} (c : A.resolve.sec.Cycle s) :
    resolved (v.send (𝟙 _) (A.resolve.res l s)) = pb l (resolved s) ≫ dcl u := by
  rw [← cancel_mono (dcl B.embed),resolved_embed,Category.assoc,
    ← B.closed_embed.dcl_comp hu,← e,hv.dcl_comp (A.closed_embed.rp l),
    ← pb_dcl l A.closed_embed.cyc,← Category.assoc,← pb_comp,resolved_embed,
    pb_dcl l (fromInt.cycle c),← dcl_comp hv.cyc ((rp l).cycle (fromInt.cycle c))]
  congr 1
  apply bijective_atOne.injective
  rw [atOne_fromInt,atOne_comp,atOne_rp,atOne_fromInt]
  rfl

namespace Tie

variable {f : Y ⟶ X} (h : A.RawSingle 0) (hf : Et f) (hs : Function.Surjective f)

lemma traces_unique {t : A.Tie f} {s s'} (a : t.Traces s) (a' : t.Traces s') (hf : Et f)
    (hs : Function.Surjective f) : resolved s = resolved s' := by
  have b := a.sub a'
  rw [sub_self] at b
  rw [← sub_eq_zero,← resolved_sub (a.cycle hs) (a'.cycle hs),
    resolved_eq_zero (b.cycle hs)]
  exact b.boundary hf hs

lemma exists_class (h : A.RawSingle 0) (hf : Et f) (hs : Function.Surjective f) :
    ∃ c : A.Tie f →+ (constant X ℤ ⟶ A),
      ∀ t s, t.Traces s → c t = resolved s := by
  choose s e using traces_some h hf hs
  let d (t : A.Tie f) := resolved (s t)
  have sub (t r) : d (t-r) = d t - d r := by
    unfold d
    rw [← resolved_sub ((e t).cycle hs) ((e r).cycle hs)]
    exact traces_unique (e _) ((e t).sub (e r)) hf hs
  have zero : d 0 = 0 := by simpa using sub 0 0
  have add (t r) : d (t+r) = d t + d r := by
    rw [← sub_eq_iff_eq_add, ← sub, add_sub_cancel_right]
  exact ⟨⟨⟨d,zero⟩,add⟩,fun t _ a => traces_unique (e t) a hf hs⟩

/-- Class of a Čech 1-cocycle, obtained by splitting it on degree zero
of an injective resolution, then differentiating. -/
def cl : A.Tie f →+ (constant X ℤ ⟶ A) :=
  (exists_class h hf hs).choose

lemma cl_eq (t : A.Tie f) {s} (a : t.Traces s) :
    cl h hf hs t = resolved s :=
  (exists_class h hf hs).choose_spec t s a

lemma deg_cl (t : A.Tie f) : Deg 1 (cl h hf hs t) := by
  obtain ⟨s,a⟩ := traces_some h hf hs t
  rw [cl_eq h hf hs _ a]
  exact deg_resolved (a.deg hs)

lemma cl_zero (t : A.Tie f) :
    cl h hf hs t = 0 ↔ ∃ s, δ A f s = t := by
  constructor
  · obtain ⟨s,a⟩ := traces_some h hf hs t
    rw [cl_eq h hf hs _ a,resolved_eq_zero (a.cycle hs)]
    exact fun b => a.coboundary hs h b
  · rintro ⟨s,rfl⟩
    rw [cl_eq h hf hs _ (traces_δ h s),resolved_zero]

lemma cl_natural {X' Y' : Land} {B : Box X'} (h' : B.RawSingle 0)
    {g : Y' ⟶ X'} (hg : Et g) (hs' : Function.Surjective g)
    {k : Y' ⟶ Y} {l : X' ⟶ X} (w : k ≫ f = g ≫ l)
    {u : (pull l A).raw B} (hu : u.Closed 0) (t : A.Tie f) :
    pb l (cl h hf hs t) ≫ dcl u = cl h' hg hs' (map u (base w t)) := by
  obtain ⟨v,hv,e⟩ := extend_resolution hu
  obtain ⟨s,a⟩ := traces_some h hf hs t
  rw [cl_eq h hf hs _ a,cl_eq h' hg hs' _ (a.natural w hv e)]
  exact (resolved_natural l hu hv e (a.cycle hs)).symm

lemma cl_surj {z : constant X ℤ ⟶ A} (d : Deg 1 z) :
    ∃ (Y : Land) (f : Y ⟶ X) (hf : Et f) (hs : Function.Surjective f)
      (t : A.Tie f), cl h hf hs t = z := by
  obtain ⟨s,ds,cs,rfl⟩ := exists_resolved d
  obtain ⟨Y,f,hf,hs,t,a⟩ := exists_traces h ds cs
  exact ⟨Y,f,hf,hs,t,cl_eq h hf hs t a⟩

end Tie
end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
