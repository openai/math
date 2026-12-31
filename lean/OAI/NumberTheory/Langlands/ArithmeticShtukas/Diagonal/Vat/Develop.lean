module

import OAI.NumberTheory.Langlands.TrialBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Vat.VatMount
public import OAI.NumberTheory.Langlands.FlatPort

/-!
# Developing raw plates into rotors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac _root_.Topology
open Filter

open Stage

namespace Vat

variable [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
    {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
    {B : ChartBook S} {σ : SpoolData K}
    {M : PackOn B K} {s : Stage σ S}
    {P Q : WireSys K} {O : Orchestra σ G H}
    (v : Vat M s P Q O) (D : Plate P) {t d : ℝ} (ht : 0 < t)

-- use res-id switch
@[instance_reducible]
private def pocket (fog : P.Spec P) (a : ∀ b, O.Arrow (D.r.T b) D.r.L) :
    Pocket P (D.r.on s) t where
  place b := v.p.fixed (a b)
  film b _ p := (v.shade ht).sp (fog.sp (D.film b p))

private theorem clip (A : ℝ) (fog : P.Spec P) (a) :
    Rotor.Clip v.p A (pocket v D ht fog a) where
  place {b} _ := ⟨a b,rfl⟩
  film {b} _ _ p := ⟨O.col _, (v.sings.col (v.g.amp.base (fog.sp (D.film b p))) t).trans
    (v.drop_eq ht _)⟩

private theorem fits {A} (g : D.Facts v.res v.inc A) (fog : P.Spec P) (a)
    (ha : ∀ b, b ∈ Set.Icc 0 A → v.Mount (D.r.read b) (fog.sp (D.den b)) (a b)) :
    (pocket v D ht fog a).Fits A where
  endpt {b} hb X := by
    change (s.actSlot t X (v.p.fixed (a b))).range =
      (v.shade ht).sp (fog.sp (D.film b ⊤))
    rw [g.top hb,fog.sp_lcyl,(v.shade ht).sp_lcyl,port_lcyl,actSlot,
      Wires.Running.coeff_wl,← s.D.R.tpp_wl, ← (ha b hb).range ht]
    exact ((s.D.R.port ht).lcyl_range ..).symm
  read hb := (ha _ hb).split
  place_empty hb := (ha _ hb).quiet
  within hb _ p := (v.shade ht).mono (fog.mono (g.within hb p))
  mono ha hab hb _ p := (v.shade ht).mono (fog.mono (g.mono ha hab hb p))

variable (a : ∀ b, O.Arrow (D.r.T b) D.r.L)

private theorem lit_proj (b) {X} (p : P.pred X) :
    v.lit ht (D.projected v.res b p) = (pocket v D ht v.residue a).projected b p := by
  rw [Plate.projected,(v.lit ht).app_map,← v.shade_inc ht]
  rfl

private theorem lit_flag (b c X) :
    v.lit ht (D.flag v.res b c X) = (pocket v D ht v.residue a).flag b c X := by
  rw [Plate.flag,(v.lit ht).app_map,← v.shade_inc ht]
  rfl

private theorem column [H.Sound] {X} (p : Q.pred X) :
    ∃ f : H.arr X X, (s.D.W.coeff (v.k.floor.fixed f) t).range = v.lit ht p := by
  let q : Sb (H.F X) := v.h.amp.base p
  obtain ⟨e⟩ := Stock.Sound.rich (W := H) (show len H.C (H.F X) =
      len H.C (bip q.obj q.quot) by rw [Length.bip]; exact ((len H.C).sb_add_quot q).symm)
  let u : Mor (H.F X) q.obj := e.hom ≫ₐ bip.fst
  have hu : u.Epic := e.hom_epic.seq (fun x =>
    ⟨(bip.inl : Mor q.obj (bip q.obj q.quot)) x, by rw [← Mor.seq_apply,bip.inl_fst, Mor.aid_apply]⟩)
  let f := u ≫ₐ q.incl
  refine ⟨f, ?_⟩
  have he := Porthole.Emb.push (v.k.w.hor ht) f ⊤
  rw [Mor.push_top, show f.range = q from (hu.range_seq q.incl).trans q.range_incl,
    show Porthole.Emb.sb (v.k.w.hor ht) (⊤ : Sb (H.F X)) = ⊤ from
      (v.k.w.hor ht).app_top,Mor.push_top,v.covered.laws.fixed ht] at he
  exact he.symm


variable (a' : ∀ b, O.Arrow (D.r.T b) D.r.L)

@[instance_reducible]
private def spin : s.Rotor P t :=
  ⟨D.r,pocket v D ht v.residue a,pocket v D ht (.id P) a'⟩

private theorem trials (c b) {X} (j : PPTrial P.pred Unit X) :
    (spin v D ht a a').trial c b j = t * D.trial v.res c b j := by
  unfold Plate.trial Rotor.trial
  rw [← (v.lit ht).rk_app, ← port_size]
  apply congrArg
  symm
  exact ((v.lit ht).toHom.pull (tRight (D.r.T b))).app_read_of j
    (fun p => lit_proj v D ht a b p) (fun _ => lit_flag v D ht a b c _)

private theorem gap_le [P.Independent] [Q.Independent]
    {A} (g : D.Facts v.res v.inc A) {c} (hc : c ∈ Set.Icc 0 A) (b)
    {X} (p : P.pred X) :
    (spin v D ht a a').thickness v.k v.g c b p ≤ t * D.gap c b p := by
  let x := D.film b p
  let y := P.ten.cyl D.r.L p ⊔ D.film c ⊤
  let φ := v.shade ht
  have ey : φ.sp y = s.D.R.cyl (s.root D.r.L) (v.drop t p) ⊔ φ.sp (D.film c ⊤) := by
    dsimp only [y,φ]
    rw [g.top hc,v.cyl_sup ht,v.drop_eq ht, (v.shade ht).sp_cyl,port_cyl]
  change (len s.D.C).sb (φ.sp x) - (len s.D.C).sb (φ.sp x ⊓
    (s.D.R.cyl (s.root D.r.L) (v.drop t p) ⊔ φ.sp (D.film c ⊤))) ≤
      t * (rk x - rk (x ⊓ y))
  rw [← ey, mul_sub, ← φ.rk_sp x, ← φ.rk_sp (x ⊓ y), ← port_size, ← port_size]
  exact sub_le_sub_left ((len s.D.C).sb_mono (φ.sp_inf_le x y)) _

private theorem image_le {X Y} (f : Mor X Y) (p : P.pred X) :
    (len s.D.C).sb ((port s ht).map f ((v.shade ht).sp (v.residue.sp p))) ≤
    (len s.D.C).sb ((port s ht).map f ((v.shade ht).sp p)) := by
  change (len s.D.C).sb ((port s ht).map f ((v.shade ht).sp (v.inc (v.res.sp p)))) ≤ _
  rw [port_size ht,port_size ht,v.shade_inc ht,← (v.lit ht).app_map,(v.lit ht).rk_app]
  exact mul_le_mul_of_nonneg_left (v.map_dom ht f p) ht.le

private theorem works [H.Sound] {ρ : ℝ} (hd : 0 < d)
    (gr : D.r.Grade σ (t+2*d) ρ) (g : D.Facts v.res v.inc (t+2*d))
    (x : ∀ b, b ∈ Set.Icc 0 (t+2*d) →
      v.Mount (D.r.read b) (v.residue.sp (D.den b)) (a b) ∧
      ∃ f, v.k.floor.fixed f = v.p.fixed (a b))
    (y : ∀ b, b ∈ Set.Icc 0 (t+2*d) → v.Mount (D.r.read b) (D.den b) (a' b)) :
    Rotor.Works v.p v.k v.g v.ζ d ρ (spin v D ht a a') := by
  have hm : t ∈ Set.Icc 0 (t+2*d) := ⟨ht.le,by linarith⟩
  refine {
    rail := gr
    x := fits v D ht g v.residue a (fun b hb => (x b hb).1)
    y := fits v D ht g (.id P) a' y
    fixed hb := (x _ hb).2
    clipX := clip v D ht _ _ a
    clipY := clip v D ht _ _ a'
    columns := ?_
    quiet := ?_
    cyl := ?_
    clear := ?_
    volume := ?_
    image := ?_ }
  · intro X z
    obtain ⟨f,hf⟩ := column v ht (D.projected v.res t z)
    exact ⟨f,hf.trans (lit_proj v D ht a t z)⟩
  · intro X z
    change s.D.R.SupportsSb ⊥ ((pocket v D ht v.residue a).projected t z)
    rw [← lit_proj, ← v.drop_inc]
    exact v.quiet ..
  · intro _ Y X z
    let pocketX := pocket v D ht v.residue a
    change (port s ht).map (tAssoc Y X (D.r.T t)).hom (pocketX.projected t (P.ten.lcyl Y z)) =
      (s.D.R.port ht).ten.lcyl (s.root Y) (pocketX.projected t z)
    unfold pocketX
    rw [← lit_proj, ← lit_proj, ← (v.lit ht).app_map,g.cyl hm,
      (v.lit ht).app_lcyl,port_lcyl]
  · intro X z q hz
    change (pocket v D ht v.residue a).projected t z = s.D.R.cyl (s.root (D.r.T t)) (v.drop t z)
    rw [v.clear hz, ← lit_proj,g.clear hm,(v.lit ht).app_cyl,port_cyl,v.drop_inc ht]
  · intro b _ X z
    change (len s.D.C).sb ((v.shade ht).sp (D.film b z)) =
      (len s.D.C).sb ((v.shade ht).sp (v.residue.sp (D.film b z)))
    rw [port_size ht,port_size ht,(v.shade ht).rk_sp,(v.shade ht).rk_sp,v.residue.rk_sp]
  · intro b _ X Y z u
    exact image_le v ht (u ▷ₐ D.r.L) (D.film b z)

variable [G.Sound] [H.Sound] [P.Independent] [Q.Independent]

private theorem develop {ρ : ℝ} (hd : 0 < d)
    (gr : D.r.Grade σ (t+2*d) ρ) (g : D.Facts v.res v.inc (t+2*d))
    (cross : ∀ {X} (p : P.pred X),
      v.lit ht (v.res.sp (D.film d p)) ≤ (v.shade ht).sp (D.film (t+2*d) p)) :
    ∃ R : s.Rotor P t, Rotor.Works v.p v.k v.g v.ζ d ρ R ∧
      (∀ a b {X} (j : PPTrial P.pred Unit X), R.trial a b j = t * D.trial v.res a b j) ∧
      (∀ {X} (p : P.pred X), R.x.film d p ≤ R.y.film (t+2*d) p) ∧
      (∀ {a}, a ∈ Set.Icc 0 (t+2*d) → ∀ b {X} (p : P.pred X),
        R.thickness v.k v.g a b p ≤ t * D.gap a b p) := by
  have get (b) : ∃ x y, b ∈ Set.Icc 0 (t+2*d) →
      (v.Mount (D.r.read b) (v.residue.sp (D.den b)) x ∧
        ∃ f, v.k.floor.fixed f = v.p.fixed x) ∧
      v.Mount (D.r.read b) (D.den b) y := by
    by_cases hb : b ∈ Set.Icc 0 (t+2*d)
    · obtain ⟨⟨y,hy⟩,⟨x,hx⟩⟩ := v.mounts (D.r.read b) (D.den b) (g.size hb) (g.read hb)
      exact ⟨x,y,fun _ => ⟨hx,hy⟩⟩
    · exact ⟨0,0,fun h => (hb h).elim⟩
  choose x y h using get
  refine ⟨spin v D ht x y,works v D ht x y hd gr g (fun b hb => (h b hb).1)
      (fun b hb => (h b hb).2),trials v D ht x y,?_,gap_le v D ht x y g⟩
  intro X p
  change (v.shade ht).sp (v.inc (v.res.sp (D.film d p))) ≤ _
  rw [v.shade_inc ht]
  exact cross p

/-- Developing a bundle from passive plates with a crossing test in the port. -/
theorem bundle (hd : 0 < d) (R : s.I → Plate P) (ρ : s.I → ℝ)
    (pos : ∀ i, 0 < ρ i)
    (grade : ∀ i, (R i).r.Grade σ (t+2*d) (ρ i))
    (facts : ∀ i, (R i).Facts v.res v.inc (t+2*d))
    (tests : ∀ {b}, 0 < b → b ≤ t+2*d → ∀ {a}, a ∈ Set.Icc 0 b →
      ∀ {X} (j : PPTrial P.pred Unit X),
        Tendsto (fun i => (R i).trial v.res a b j / ρ i) s.U.f
          (𝓝 (Rotor.target v.k v.g a b j)))
    (cross : ∀ i {X} (p : P.pred X),
      v.lit ht (v.res.sp ((R i).film d p)) ≤ (v.shade ht).sp ((R i).film (t+2*d) p))
    (thin : ∀ {X} (p : P.pred X) {ε : ℝ}, 0 < ε → ∃ δ > 0,
      ∀ {a b}, 0 ≤ a → a ≤ b → b ≤ t+2*d → b-a ≤ δ →
        ∀ᶠ i in s.U.f, (R i).gap a b p / ρ i ≤ ε * (b-a)) :
    ∃ R' : s.I → s.Rotor P t, Rotor.Bundle v.p v.k v.g v.ζ d ρ R' := by
  choose R' hw htst hc hg using fun i => develop v (R i) ht hd (grade i) (facts i) (cross i)
  refine ⟨R',pos,hw,?_,fun p => .of_forall fun i => hc i p,?_⟩
  · intro b hb hb' a ha X j
    apply (tests hb hb' ha j).congr
    intro i
    rw [htst,mul_div_mul_left _ _ ht.ne']
  · intro X p ε hε
    obtain ⟨δ,hδ,h⟩ := thin p hε
    refine ⟨δ,hδ,?_⟩
    intro a b ha hab hb hm
    filter_upwards [h ha hab hb hm] with i hi
    refine (div_le_div_of_nonneg_right (hg i ⟨ha,hab.trans hb⟩ b p)
      (mul_pos ht (pos i)).le).trans ?_
    rw [mul_div_mul_left _ _ ht.ne']
    exact hi

end Vat

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
