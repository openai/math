module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Spring.Grove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedBaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EtBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LeftDerived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BoxPush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ThinBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RightImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Baer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Direct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Generator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Spring.Generic

/-!
# Base change for stages and the geometric generic point

For the geometric generic point and its base-change property, see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.exists_geoBC`.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

/-!
## Single-germ spreading

Given stage p : P ⟶ S, box A on S and raw map t : T → A_P.
We can refine the stage to get a noetherian D on S mapping to A,
factoring over P via a map D_P → T which hits a given germ.
-/

namespace BSD.Moon.Spring

open Land Box

variable {P S : Land}

/-- Noetherian and concentrated in degree zero. -/
structure Probe (D : Box S) : Prop where
  noeth : Noeth D
  single : D.RawSingle 0

lemma Probe.pull {D : Box S} (h : Probe D) (p : P ⟶ S) : Probe (pull p D) :=
  ⟨h.noeth.pull p, fun _ ↦ h.single _⟩

variable {p : P ⟶ S} {T : Box P} {A : Box S}

/-- Once we have compatible sections, take D free on the chart. -/
private lemma free {V W : Land} {f : V ⟶ S} {i : W ⟶ V} {g : W ⟶ P}
    (t : T.raw (pull p A)) (hf : Et f) (h : PB i g f p)
    (s : (pull f A).sec) (x : (pull g T).sec)
    (hs : ∀ w, A.castStalk (atPt h.w w) (s (i w)) = t (g w) (x w)) (w : W.Pt) :
    ∃ (D : Box S) (u : D.raw A) (r : (pull p D).raw T),
      Probe D ∧ rp p u = t.comp r ∧ x w ∈ Set.range (r (g w)) := by
  let D := left hf (constant V ℤ)
  have j := rawCocartLeft hf (constant V ℤ)
  have k := j.bc h hf
  obtain ⟨u, eu⟩ := (j.bij A).2 (fromInt s)
  obtain ⟨r, er⟩ := (k.bij T).2 (fromInt x)
  beta_reduce at eu er
  refine ⟨D, u, r, ⟨(Noeth.constant ..).left hf, (constant_rawSingle _ _).left hf⟩, ?_, ?_⟩
  · apply k.cancel
    rw [← shiftRawCocart_rp, eu, raw.rp_comp, raw.comp_assoc, er]
    apply bijective_atOne.1
    apply sec.ext
    intro w
    change A.castStalk (atPt h.w w) (atOne (fromInt s) (i w)) =
      t (g w) (atOne (fromInt x) w)
    rw [atOne_fromInt, atOne_fromInt]
    exact hs w
  · exact ⟨_, DFunLike.congr_fun ((congrArg (⇑atOne) er).trans (atOne_fromInt x)) w⟩

/-- Variant of Charts: if W is étale over P mapping into
a chart V étale over S, spread it together with that map. -/
private lemma charts_over (G : Grove P) {s : G.State S} (hp : G.Stage s p)
    {V W : Land} {f : V ⟶ S} {i : W ⟶ V} {g : W ⟶ P}
    (hf : Et f) (hg : Et g) (w : i ≫ f = g ≫ p) :
    ∃ (S' : Land) (s' : G.State S') (q : P ⟶ S') (e : S' ⟶ S),
      G.Stage s' q ∧ G.Step s s' e ∧ q ≫ e = p ∧
      ∃ (V' : Land) (a : V' ⟶ V) (j : W ⟶ V') (k : V' ⟶ S'),
        a ≫ f = k ≫ e ∧ PB j g k q ∧ Et k ∧ j ≫ a = i := by
  obtain ⟨_, _, _, h⟩ := hf.ft.pb p
  obtain ⟨d, rfl, rfl⟩ := h.exists_lift _ _ w
  obtain ⟨_, _, _, _, hq, b, rfl, _, _, _, a, k, u, l, h₁, h₂, rfl, h₃, hl⟩ :=
    G.charts hp hf.ft h (Et.of_comp hg (hf.bc h))
  refine ⟨_, _, _, _, hq, b, rfl, _, l ≫ a, u, l ≫ k, ?_, h₃.paste_vert h₁,
    hl.comp (hf.bc h₂), ?_⟩
  · rw [Category.assoc, h₂.w]; rfl
  · rw [← Category.assoc, h₃.w]; rfl

private lemma cast_trans {x y z : S.Pt} (h : x = y) (k : y = z) (a : A.stalk x) :
    A.castStalk k (A.castStalk h a) = A.castStalk (h.trans k) a := by
  cases h; cases k; rfl

/-- Realize germ via sections on charts, the second spreading back. -/
private lemma germ_sections (t : T.raw (pull p A))
    (R : ∀ y, T.stalk y → Prop)
    (h : ∀ {V W : Land} (f : V ⟶ S) (i : W ⟶ V) (g : W ⟶ P)
      (e : i ≫ f = g ≫ p) (s : (pull f A).sec) (x : (pull g T).sec),
      Et f → Et g → (∀ w, A.castStalk (atPt e w) (s (i w)) = t (g w) (x w)) →
        ∀ w, R (g w) (x w)) :
    ∀ y b, R y b := by
  refine T.germ_ind R ?_
  intro U g₀ hg₀ x hx
  have ht : A.Gl (g₀ ≫ p) (fun y ↦ t (g₀ y) (x y)) := t.gl hx
  refine ht.loc_et.here _ ?_
  rintro W a ha ⟨V, f, s, i, e, hf, hs, r⟩
  exact h f i (a ≫ g₀) e ⟨_, hs⟩ ⟨_, hx.res a⟩ hf (ha.comp hg₀) r

/-- Spread a factorization hitting one germ. -/
lemma Grove.germ (G : Grove P) {s : G.State S} (hp : G.Stage s p)
    (t : T.raw (pull p A)) :
    ∀ y (x : T.stalk y),
    ∃ (S' : Land) (s' : G.State S') (q : P ⟶ S') (e : S' ⟶ S),
      G.Stage s' q ∧ G.Step s s' e ∧ q ≫ e = p ∧
      ∃ (D : Box S') (u : D.raw (pull e A)) (r : (pull q D).raw T),
        Probe D ∧ HEq (rp q u) (t.comp r) ∧ x ∈ Set.range (r y) := by
  refine germ_sections t _ ?_
  intro V W f i g eqn v x hf hg hv w
  obtain ⟨_, _, q, e, hq, b, rfl, _, a, j, k, eqn', h, hk, rfl⟩ := charts_over G hp hf hg eqn
  let v' : (pull k (pull e A)).sec := ⟨_, (v.glPull.res a).rebase eqn'⟩
  obtain ⟨D, u, r, probe, eu, hit⟩ :=
    free (A := pull e A) t hk h v' x
      (fun w ↦ (cast_trans (atPt eqn' (j w)) (congrArg e (atPt h.w w)) _).trans (hv w))
      w
  exact ⟨_, _, _, _, hq, b, rfl, D, u, r, probe, heq_of_eq eu, hit⟩

/-- Hit one germ from a probe after refinement. -/
lemma Grove.hit (G : Grove P) {s : G.State S} (hp : G.Stage s p)
    (T : Box P) (y : P.Pt) (x : T.stalk y) :
    ∃ (S' : Land) (s' : G.State S') (q : P ⟶ S') (e : S' ⟶ S),
      G.Stage s' q ∧ G.Step s s' e ∧ q ≫ e = p ∧
      ∃ (D : Box S') (r : (pull q D).raw T), Probe D ∧ x ∈ Set.range (r y) := by
  obtain ⟨_, _, _, _, a, b, w, _, _, _, c, -, d⟩ :=
    G.germ hp (0 : T.raw (pull p (constant S ℤ))) y x
  exact ⟨_, _, _, _, a, b, w, _, _, c, d⟩

end BSD.Moon.Spring

/-!
## Spreading factorizations and vanishing from noetherian probes
-/

namespace BSD.Moon.Spring

open Land Box

variable {P S : Land} {p : P ⟶ S} {A B : Box S} {T : Box P}

lemma Probe.prod (h : Probe A) (k : Probe B) : Probe (A.prod B) :=
  ⟨h.noeth.of_exact k.noeth (prod.ses A B).exact, h.single.prod k.single⟩

lemma Probe.sub (h : Probe A) (U : A.Sub) : Probe U.sub :=
  ⟨h.noeth.sub U, h.single.sub U⟩

lemma Probe.closed (h : Probe A) (k : Probe B) (u : A.raw B) : u.Closed 0 :=
  ⟨h.single.raw k.single _, (h.single.raw k.single).d _⟩

namespace Grove

/-! ### Vanishing -/

private lemma kernel (h : Probe A) (u : A.raw B) :
    ∃ U : A.Sub, ∀ x t, t ∈ U x ↔ u x t = 0 := by
  refine ⟨⟨fun x ↦ ⟨(u x).val.ker, ?_, ?_⟩, fun _ _ _ hs ↦ (u.gl hs).sep⟩,
    fun _ _ ↦ Iff.rfl⟩
  · intro t _
    rw [h.single.zeroD]
    exact map_zero _
  · intro t ht i
    rw [(h.single x t).part]
    split
    · exact ht
    · exact map_zero _

/-- A map out of a probe that dies at P dies after refinement. -/
lemma vanishing (G : Grove P) {s : G.State S} (hp : G.Stage s p)
    (h : Probe A) (u : A.raw B) (hu : rp p u = 0) :
    ∃ (S' : Land) (s' : G.State S') (q : P ⟶ S') (e : S' ⟶ S),
      G.Stage s' q ∧ G.Step s s' e ∧ q ≫ e = p ∧ rp e u = 0 := by
  obtain ⟨U, hU⟩ := kernel h u
  have iff x t := (U.π_eq_zero x t).trans (hU x t)
  obtain ⟨D, hc, w⟩ := (h.noeth.quot U).zero_locus
  have mem x : x.top ∈ D ↔ Subsingleton (U.quot.stalk x) := Set.ext_iff.mp w x
  have avoid : ∀ x, p.scm x ∉ Dᶜ := by
    intro x
    obtain ⟨y, rfl⟩ := P.top_surjective x
    rw [Set.notMem_compl_iff, ← apply_top, mem]
    have all (d : U.quot.stalk (p y)) : d = 0 := by
      obtain ⟨t, rfl⟩ := U.epic_π _ d
      exact (iff _ _).mpr (congr($hu y t))
    exact ⟨fun a b ↦ (all a).trans (all b).symm⟩
  obtain ⟨_, _, _, e, hq, b, rfl, he⟩ := G.clearing hp hc.compl avoid
  refine ⟨_, _, _, _, hq, b, rfl, raw.ext' fun x t ↦ (iff (e x) _).mp ?_⟩
  have hx := he x.top
  rw [Set.notMem_compl_iff, ← apply_top, mem] at hx
  exact Subsingleton.elim ..

/-! ### Spreading with surjectivity onto probe -/

private lemma combine {B C : Box S} (hb : Probe B) (hc : Probe C)
    {t : T.raw (pull p A)}
    (u : B.raw A) (r : (pull p B).raw T) (w : rp p u = t.comp r)
    (v : C.raw A) (s : (pull p C).raw T) (w' : rp p v = t.comp s) :
    ∃ (D : Box S) (f : D.raw A) (f' : (pull p D).raw T),
      Probe D ∧ rp p f = t.comp f' ∧
        (∀ x, Set.range (r x) ⊆ Set.range (f' x)) ∧
        (∀ x, Set.range (s x) ⊆ Set.range (f' x)) := by
  refine ⟨_, prod.desc u v, prod.desc r s, hb.prod hc, ?_, ?_, ?_⟩
  · change prod.desc (rp p u) (rp p v) = t.comp (prod.desc r s)
    rw [w, w']
    unfold prod.desc
    rw [raw.comp_add]
    rfl
  · rintro x _ ⟨a, rfl⟩
    exact ⟨_, congr($(prod.desc_inl r s) x a)⟩
  · rintro x _ ⟨a, rfl⟩
    exact ⟨_, congr($(prod.desc_inr r s) x a)⟩

/-- When targeting a probe, spread with surjectivity, by maximizing image. -/
lemma spread (G : Grove P) {s : G.State S} (hp : G.Stage s p)
    (ht : Probe T) (t : T.raw (pull p A)) :
    ∃ (S' : Land) (s' : G.State S') (q : P ⟶ S') (e : S' ⟶ S),
      G.Stage s' q ∧ G.Step s s' e ∧ q ≫ e = p ∧
      ∃ (D : Box S') (u : D.raw (pull e A)) (r : (pull q D).raw T),
        Probe D ∧ HEq (rp q u) (t.comp r) ∧ r.Epic := by
  obtain ⟨U, ⟨_, _, q, e, hq, b, rfl, B, u, r, hb, w, contains⟩, max⟩ :=
    ht.noeth.maximal
      (fun U ↦ ∃ (S' : Land) (s' : G.State S') (q : P ⟶ S') (e : S' ⟶ S),
        G.Stage s' q ∧ G.Step s s' e ∧ q ≫ e = p ∧
        ∃ (D : Box S') (u : D.raw (pull e A)) (r : (pull q D).raw T),
          Probe D ∧ HEq (rp q u) (t.comp r) ∧ ∀ x, (U x : Set _) ⊆ Set.range (r x))
      ⟨⊥, _, _, _, _, hp, G.step_id _, rfl, constant S ℤ, 0, 0,
        ⟨Noeth.constant _ _, constant_rawSingle _ _⟩,
        heq_of_eq (raw.comp_zero _).symm, fun _ _ hz ↦ ⟨0, Eq.symm hz⟩⟩
  refine ⟨_, _, _, _, hq, b, rfl, B, u, r, hb, w, ?_⟩
  intro x z
  obtain ⟨_, _, q', e', hq', b', rfl, C, v, r', hc, w', hit⟩ :=
    G.germ (A := pull e A) hq t x z
  obtain ⟨D, f, f', hd, wf, l, l'⟩ :=
    combine (p := q') (hb.pull e') hc (t := t)
      (rp e' u) r (eq_of_heq w) v r' (eq_of_heq w')
  have c := (hd.pull q').closed ht f'
  have le := max c.range
    (fun y _ m ↦ (l y) (contains y m))
    ⟨_, _, _, _, hq', G.step_comp b b', rfl, D, f, f', hd, heq_of_eq wf, fun _ _ m ↦ m⟩
  exact contains x (le x (l' x hit))

end Grove

end BSD.Moon.Spring

/-!
## Interpolation and preservation of injectives along stages
-/

namespace BSD.Moon.Spring

open Land Box

variable {P S : Land} {p : P ⟶ S} {A I D : Box S} {T : Box P}

private lemma extend (hi : I.Inj) (u : D.raw A) (v : D.raw I) (c : u.Closed 0)
    (h : v.comp c.ker.ι = 0) : ∃ f : A.raw I, f.comp u = v := by
  obtain ⟨g, rfl⟩ :=
    c.epic_rangeRestrict.exists_desc c.closed_rangeRestrict.deg v fun x y e ↦
      (c.ker.comp_ι_eq_zero v).mp h x y (congrArg Subtype.val e)
  obtain ⟨f, rfl⟩ := hi.extend c.range.closed_ι.deg c.range.monic_ι g
  exact ⟨f, rfl⟩

namespace Grove

private lemma extend_after (G : Grove P) {s : G.State S} (hp : G.Stage s p)
    (ha : Probe A) (hi : I.Inj) (hd : Probe D) {d : T.raw (pull p A)} (m : d.Monic)
    (t : T.raw (pull p I)) (u : D.raw A) (v : D.raw I)
    {r : (pull p D).raw T} (epi : r.Epic) (hu : rp p u = d.comp r) (hv : rp p v = t.comp r) :
    ∃ (S' : Land) (s' : G.State S') (q : P ⟶ S') (e : S' ⟶ S),
      G.Stage s' q ∧ G.Step s s' e ∧ q ≫ e = p ∧
      ∃ (f : (pull e A).raw (pull e I)) (g : (pull p A).raw (pull p I)),
        HEq (rp q f) g ∧ g.comp d = t := by
  have c := hd.closed ha u
  have h : r.comp (rp p c.ker.ι) = 0 := by
    apply m.cancel
    rw [← raw.comp_assoc, ← hu, ← raw.rp_comp, c.comp_ker, map_zero, raw.comp_zero]
  obtain ⟨_, _, q, e, hq, b, rfl, zero⟩ :=
    G.vanishing hp (hd.sub c.ker) (v.comp c.ker.ι)
      (by rw [raw.rp_comp, hv, raw.comp_assoc, h, raw.comp_zero])
  obtain ⟨f, hf⟩ := extend (hi.pull (G.étale b)) _ (rp e v) (c.rp e) zero
  refine ⟨_, _, _, _, hq, b, rfl, f, rp q f, .rfl, epi.cancel ?_⟩
  rw [raw.comp_assoc, ← hu, ← hv]
  exact congr(rp q $hf)

/-- Extend to the whole probe and spread the extension to a refinement. -/
lemma interpolate (G : Grove P) {s : G.State S} (hp : G.Stage s p)
    (ha : Probe A) (hi : I.Inj) (ht : Probe T) {d : T.raw (pull p A)} (m : d.Monic)
    (t : T.raw (pull p I)) :
    ∃ (S' : Land) (s' : G.State S') (q : P ⟶ S') (e : S' ⟶ S),
      G.Stage s' q ∧ G.Step s s' e ∧ q ≫ e = p ∧
      ∃ (f : (pull e A).raw (pull e I)) (g : (pull p A).raw (pull p I)),
        HEq (rp q f) g ∧ g.comp d = t := by
  obtain ⟨_, _, q, e, hq, b, rfl, D, w, r, hd, hw, epi⟩ :=
    G.spread (A := A.prod I) hp ht (prod.lift d t)
  obtain ⟨_, _, _, _, hq', b', rfl, f, g, hf, hg⟩ :=
    G.extend_after hq (ha.pull e) (hi.pull (G.étale b)) hd m t
      ((rp e (prod.fst A I)).comp w) ((rp e (prod.snd A I)).comp w) epi
      (by
        rw [raw.rp_comp, eq_of_heq hw, ← raw.comp_assoc]
        exact congr($(prod.fst_lift d t) |>.comp r))
      (by
        rw [raw.rp_comp, eq_of_heq hw, ← raw.comp_assoc]
        exact congr($(prod.snd_lift d t) |>.comp r))
  exact ⟨_, _, _, _, hq', G.step_comp b b', rfl, f, g, hf, hg⟩

/-- Spread maps from probes into injectives. -/
lemma lift (G : Grove P) {s : G.State S} (hp : G.Stage s p)
    (ha : Probe A) (hi : I.Inj) (t : (pull p A).raw (pull p I)) :
    ∃ (S' : Land) (s' : G.State S') (q : P ⟶ S') (e : S' ⟶ S),
      G.Stage s' q ∧ G.Step s s' e ∧ q ≫ e = p ∧
      ∃ f : (pull e A).raw (pull e I), HEq (rp q f) t := by
  obtain ⟨_, _, _, _, hq, b, w, f, _, hf, rfl⟩ :=
    G.interpolate hp ha hi (ha.pull p) (bij_rid _).monic t
  exact ⟨_, _, _, _, hq, b, w, f, hf⟩

open Plate in
/-- Pulling along a stage preserves injectives. -/
lemma injective (G : Grove P) {s : G.State S} (hp : G.Stage s p)
    (hi : I.Inj) : (pull p I).Inj := by
  -- As generators take probes available on refinements
  refine of_baer
    (fun T ↦ ∃ (S' : Land) (s' : G.State S') (q : P ⟶ S') (e : S' ⟶ S),
      G.Stage s' q ∧ G.Step s s' e ∧ q ≫ e = p ∧ ∃ D, Probe D ∧ pull q D = T) ?_ ?_ ?_
  · rintro _ ⟨_, _, _, _, -, -, -, _, hd, rfl⟩
    exact (hd.pull _).single
  · intro T y i x hx
    obtain ⟨_, _, q, _, hq, b, w, D, r, hd, d, rfl⟩ := G.hit hp T y x
    refine ⟨pull q D, ⟨_, _, _, _, hq, b, w, D, hd, rfl⟩, _, DG.deg_part _ i r, d, ?_⟩
    rw [raw.part_apply, DG.iHom.part_apply _ _ ((hd.pull q).single y d), zero_add]
    exact hx
  · rintro _ ⟨_, _, q, _, hq, b, rfl, _, hd, rfl⟩ U i t -
    obtain ⟨_, _, _, _, -, -, -, _, g, -, hg⟩ :=
      G.interpolate hq hd (hi.pull (G.étale b)) ((hd.pull q).sub U) U.monic_ι t
    exact ⟨g, hg⟩

end Grove

end BSD.Moon.Spring

/-!
## Raw base change for stages, with injective target
-/

namespace BSD.Moon.Spring

namespace Grove

open Land Box

variable {P S X Y : Land} {p : P ⟶ S} {i : Y ⟶ X} {g : Y ⟶ P} {f : X ⟶ S}
  {I : Box X} {B D : Box S} {r : (pull f B).raw I}

section Horizontal

variable {X' S' : Land} {j : Y ⟶ X'} {q : P ⟶ S'} {k : X' ⟶ S'} {a : X' ⟶ X} {e : S' ⟶ S}

private lemma trans {A C D : Box Y} (h : A = C) (m : C = D) :
    (reqTo m).comp (reqTo h) = reqTo (h.trans m) := by
  cases h; cases m; rfl

private lemma horizontal (h₁ : j ≫ k = g ≫ q) (h₂ : a ≫ f = k ≫ e)
    (h : (j ≫ a) ≫ f = g ≫ q ≫ e)
    {A : Box X'} (w : (pull (a ≫ f) D).raw A) :
    shiftRawCart (A := pull e D) h₁ (w.comp (rebase h₂.symm D)) =
      (rp j w).comp (rebase h.symm D) := by
  rw [shiftRawCart_apply, raw.rp_comp, raw.comp_assoc]
  congr 1
  exact trans _ (congrArg (fun z ↦ pull j (pull z D)) h₂.symm)

private lemma shift_twice (h₁ : j ≫ k = g ≫ q) (h₂ : a ≫ f = k ≫ e)
    (h : (j ≫ a) ≫ f = g ≫ q ≫ e) (r : (pull f B).raw I) :
    shiftRawCart h₁ (shiftRawCart h₂ r) = shiftRawCart h r :=
  horizontal h₁ h₂ h _

private lemma undo (h : i ≫ f = g ≫ p) (t : (pull (g ≫ p) D).raw (pull i I)) :
    (t.comp (rebase h D)).comp (rebase h.symm D) = t :=
  congr(t.comp $(trans _ _))

end Horizontal

/-- Test uniqueness on probes: a map D → B whose adjoint
dies over Y vanishes over P. -/
private lemma mono_test (G : Grove P) {s : G.State S} (hp : G.Stage s p) (hf : Ft f)
    (h : PB i g f p) (cart : RawCart f r)
    (hd : Probe D) (u : D.raw B)
    (hu : (shiftRawCart h.w r).comp (rp g (rp p u)) = 0) : rp p u = 0 := by
  rw [← shiftRawCart_rp, shiftRawCart_apply] at hu
  have zero : rp i (r.comp (rp f u)) = 0 :=
    (bij_reqTo _).epic.cancel (hu.trans (raw.zero_comp _).symm)
  obtain ⟨X', ⟨S', _, q, k, _, _⟩, j, a, _, ⟨e, b, w, h'⟩, _, z⟩ :=
    (G.branch g).vanishing (G.branch_stage hp hf h) (hd.pull f) _ zero
  dsimp only at e b w h'
  subst p
  have : rp e u = 0 := by
    apply (cart.bc h' (G.étale b)).cancel
    rw [map_zero, raw.comp_zero, ← shiftRawCart_rp, shiftRawCart_apply, z, raw.zero_comp]
  rw [rp_pull, this, map_zero]

/-- Test existence on probes: any would-be adjoint over P has
a preimage. -/
private lemma epi_test (G : Grove P) {s : G.State S} (hp : G.Stage s p) (hf : Ft f)
    (h : PB i g f p) (cart : RawCart f r) (hi : I.Inj)
    (hd : Probe D) (t : (pull g (pull p D)).raw (pull i I)) :
    ∃ v : (pull p D).raw (pull p B), (shiftRawCart h.w r).comp (rp g v) = t := by
  obtain ⟨X', ⟨S', _, q, k, _, _⟩, j, a, hj, ⟨e, b, w, h'⟩, rfl, u, hu⟩ :=
    (G.branch g).lift (G.branch_stage hp hf h) (hd.pull f) hi (t.comp (rebase h.w D))
  dsimp only at e b w h'
  subst p
  change PB j g k q at hj
  obtain ⟨z, hz⟩ := ((cart.bc h' (G.étale b)).bij (pull e D)).2 (u.comp (rebase h'.w.symm D))
  refine ⟨rp q z, ?_⟩
  erw [← shift_twice hj.w h'.w h.w, ← shiftRawCart_rp hj.w z]
  beta_reduce at hz
  erw [hz, horizontal hj.w h'.w h.w, eq_of_heq hu]
  exact undo h.w t

/-- By single-germ spreading, the uniqueness test also applies
without probe restriction and with arbitrary source over P. -/
private lemma unique_zero (G : Grove P) {s : G.State S} (hp : G.Stage s p) (hf : Ft f)
    (h : PB i g f p) (cart : RawCart f r) {T : Box P}
    (t : T.raw (pull p B)) (hu : (shiftRawCart h.w r).comp (rp g t) = 0) : t = 0 := by
  refine raw.ext' fun y x ↦ ?_
  obtain ⟨_, _, q, e, hq, b, rfl, D, u, z, hd, w, d, rfl⟩ := G.germ hp t y x
  obtain ⟨_, _, _, _, h₁, h₂, rfl⟩ := split hf h
  have zero : rp q u = 0 := by
    apply G.mono_test hq (hf.bc h₂) h₁ (cart.bc h₂ (G.étale b)) hd
    erw [shift_twice h₁.w h₂.w h.w, eq_of_heq w, raw.rp_comp, ← raw.comp_assoc, hu, raw.zero_comp]
  exact congr($((eq_of_heq w).symm.trans zero) y d)

private lemma comparison (G : Grove P) {s : G.State S} (hp : G.Stage s p) (hf : Ft f)
    (h : PB i g f p) (cart : RawCart f r) (hi : I.Inj)
    {C : Box P} {u : (pull g C).raw (pull i I)} (cu : RawCart g u)
    (v : (pull p B).raw C) (cv : v.Closed 0)
    (w : u.comp (rp g v) = shiftRawCart h.w r) :
    v.Bij := by
  apply RawMap.Monic.bij
  · -- By uniqueness, kernel inclusion is zero
    have zero : cv.ker.ι = 0 := by
      apply G.unique_zero hp hf h cart
      rw [← w, raw.comp_assoc, ← raw.rp_comp, cv.comp_ker, map_zero, raw.comp_zero]
    intro y
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    exact congr($zero y ⟨x, hx⟩)
  · -- Every germ hit: comes from a probe, use existence on probes
    intro y c
    obtain ⟨_, _, q, e, hq, b, rfl, D, t, hd, d, rfl⟩ := G.hit hp C y c
    obtain ⟨_, _, _, _, h₁, h₂, rfl⟩ := split hf h
    obtain ⟨z, hz⟩ := G.epi_test hq (hf.bc h₂) h₁ (cart.bc h₂ (G.étale b))
      (hi.pull ((G.étale b).bc h₂.flip)) hd (u.comp (rp g t))
    have eqn : v.comp z = t := by
      apply cu.cancel
      rw [raw.rp_comp, ← raw.comp_assoc, w, ← shift_twice h₁.w h₂.w h.w]
      exact hz
    exact ⟨_, congr($eqn y d)⟩

/-- Raw base change with injective target. -/
lemma raw (G : Grove P) {s : G.State S} (hp : G.Stage s p) (hf : Ft f)
    (h : PB i g f p) (cart : RawCart f r) (hi : I.Inj) :
    RawCart g (shiftRawCart h.w r) :=
  have c := cart.closed.shiftRawCart h.w
  have cu := cartPush g (pull i I)
  (rawCart_iff c).mpr (G.comparison hp hf h cart hi cu _ (cu.closed_lift c) (cu.fac _))

end Grove

end BSD.Moon.Spring

/-!
## Derived base change for stages and application to the generic point
-/

namespace BSD.Moon.Spring

open Land Box

variable {P S : Land} {p : P ⟶ S}

/-- Base change for every finite type family and arbitrary coefficients. -/
@[expose] public def Every (p : P ⟶ S) : Prop :=
  ∀ {X Y : Land} {f : X ⟶ S}, Ft f →
    ∀ {i : Y ⟶ X} {g : Y ⟶ P} (h : PB i g f p) (B : Box X), BC h.w B

lemma Grove.every (G : Grove P) {s : G.State S} (hp : G.Stage s p) : Every p := by
  intro X Y f hf i g h B
  have c := cartPush f B.resolve
  rw [bc_iso_iff (dcl B.embed), (c.cart B.inj_resolve).bc_iff, shiftCart_dcl _ c.closed.cyc]
  exact (G.raw hp hf h c B.inj_resolve).cart
    ((G.branch g).injective (G.branch_stage hp hf h) B.inj_resolve)

@[expose] public def Robust (p : P ⟶ S) : Prop :=
  ∀ {X Y : Land} {f : X ⟶ S}, Ft f →
    ∀ {i : Y ⟶ X} {g : Y ⟶ P}, PB i g f p → Every i

lemma Grove.robust (G : Grove P) {s : G.State S} (hp : G.Stage s p) : Robust p :=
  fun hf _ _ h ↦ (G.branch _).every (G.branch_stage hp hf h)

variable {T : Land} {e : S ⟶ T}

lemma Every.comp (hp : Every p) (he : Every e) : Every (p ≫ e) := by
  intro X Y f hf i g h B
  obtain ⟨_, _, _, _, h₁, h₂, rfl⟩ := Grove.split hf h
  exact (hp (hf.bc h₂) h₁ _).paste_horiz (he hf h₂ B)

lemma Robust.comp (hp : Robust p) (he : Robust e) : Robust (p ≫ e) := by
  intro X Y f hf i g h
  obtain ⟨_, _, _, _, h₁, h₂, rfl⟩ := Grove.split hf h
  exact Every.comp (hp (hf.bc h₂) h₁) (he hf h₂)

lemma Robust.et (hp : Et p) : Robust p := by
  intro _ _ _ _ _ _ h _ _ _ _ _ _ h'
  exact bc_et h' (hp.bc h.flip)

private lemma intEvery (hp : IntMap p) (bij : Function.Bijective p) : Every p := by
  intro _ _ _ _ _ _ h
  exact bc_by_thin_bij h (.of_injective hp bij.1) bij

lemma Robust.int (hp : IntMap p) (bij : Function.Bijective p) : Robust p := by
  intro X Y f _ i g h
  refine intEvery (hp.bc h.flip) ⟨?_, ?_⟩
  · intro x y e
    exact h.pt_ext e (bij.1 (by rw [← h.apply, ← h.apply, e]))
  · intro x
    obtain ⟨y, w⟩ := bij.2 (f x)
    obtain ⟨z, rfl, -⟩ := h.exists_pt _ _ w.symm
    exact ⟨_, rfl⟩

public lemma result (S : Land) [AlgebraicGeometry.IsIntegral S.scm] :
    ∃ (K : Type) (_ : Field K) (_ : Countable K), IsAlgClosed K ∧ ∃ p : spec K ⟶ S,
      AlgebraicGeometry.IsDominant p.scm ∧ Robust p := by
  obtain ⟨K, _, _, k, _, _, _, _, _, G, _, hv, bij, hq, he, dom⟩ := generic_factor S
  exact ⟨K, _, _, k, _, dom,
    Robust.comp (Robust.int hv bij) (Robust.comp (G.robust hq) (Robust.et he))⟩

end BSD.Moon.Spring

end OAI.NumberTheory.BirchSwinnertonDyer
