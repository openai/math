module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Exposure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Shoal

/-!
# Through a real realization

Transfer of clarity, darkness, and the quantitative descent
obstruction from the integral seam. We require preservation of
joint clarity, and a rank upper bound in terms of the integral rank;
structure flows through the realized transaction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Filter SharedCat BSD.Bound Log
open P2 P3.Vol
open scoped Cut

variable {C : Context} {W : WX C}

/-- Requirements on real realization of coefficients. -/
structure Dawn (F : W.vp ⥤ W.arch.Cat) : Prop where
  rank (Z : W.vp) (i : W.α) :
    ((W.arch.eval i).obj (F.obj Z)).dim ≤ C.R.rankA.raw (𝟙 (Z.raw i))
  clear {X : Night W} {x : W.I} (h : Flickers X x) {d R} (r : Snap X d R) :
    Clear (fun U => F.map (r.photo r (paint X x U)))

variable {F : W.vp ⥤ W.arch.Cat}

/-- Slot transport to daylight. -/
abbrev Daybreak (F : W.vp ⥤ W.arch.Cat) [F.Additive]
    (X : Night W) (Y : Daylit W) :=
  Txn (Obj.change F) (TMap.id W.T) X Y

variable {R S T Z : W.vp} {R' S' T' : W.arch.Cat} {d b : W.T}
    {X Y : Night W} {X' Y' : Daylit W}

lemma Dawn.cheap (h : Dawn F) {i : W.α} {q : R ⟶ Z}
    {f : (W.arch.eval i).obj (F.obj R) ⟶ (W.arch.eval i).obj T'}
    (k : Divides ((W.arch.eval i).map (F.map q)) f) :
    Ban.arrowRank f ≤ C.R.rankA.raw (𝟙 (Z.raw i)) := by
  obtain ⟨_,rfl⟩ := k
  exact (Ban.arrowRank_comp_le_left (finite_eval ..) ..).trans
    ((Ban.arrowRank_le_target (finite_eval ..) (finite_eval ..) _).trans (h.rank Z i))

variable [F.Additive]

namespace Daybreak

variable (D : Daybreak F X X') (E : Daybreak F Y Y')
    (r : Snap X d R)

def rise : Snap X' d (F.obj R) := r.travel D

lemma natural {f : X ⟶ Y} {g : X' ⟶ Y'} (rel : D.NatRel E f g) (s : Snap Y d S) :
    (D.rise r).photo (E.rise s) g = F.map (r.photo s f) :=
  r.travel_photo D E s rel

lemma rise_map (s : Snap X b S) (i : d ⟶ b) :
    (D.rise r).send (D.rise s) ((Γ X').map i) = F.map (r.send s ((Γ X).map i)) :=
  r.travel_send D D s (Txn.naturality D i.le)

variable {x y : W.I}

lemma paint_photo (c : MarkCRT X) (c' : MarkCRT X') (m : Marked X x) (m' : Marked X' x)
    (U : Zones W) :
    (D.rise r).photo (D.rise r) (paint X' x U) = F.map (r.photo r (paint X x U)) := by
  have sync : Sync (TMap.id W.T) id x x :=
    fun a => ⟨a,fun _ => rfl⟩
  exact D.natural D r (c.txn c' m m' sync D U) r

lemma flame_photo (k : Gleam W X x y) (c : MarkCRT X') (m : Marked X' x) (n : Marked X' y)
    (a : Tile) (u : Set a.Cell) :
    (D.rise r).photo (D.rise r) (flame X' x y a u) = F.map (r.photo r (flame X x y a u)) := by
  rw [flame,flame,Snap.photo_sum,Snap.photo_sum,F.map_sum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [magnify,magnify,Snap.photo_comp _ (D.rise r),Snap.photo_comp _ r,
    D.paint_photo r k.pal.crt c k.xmark m,D.paint_photo r k.pal.crt c k.ymark n,F.map_comp]

include D in
lemma monochrome (h : Dawn F) (px : IsPMat W.rays X)
    (c : MarkCRT X) (c' : MarkCRT X') (m : Marked X x) (m' : Marked X' x)
    (f : Flickers X x) : Monochrome X' x := by
  filter_upwards [px.repr_high] with d k
  obtain ⟨_,⟨r⟩⟩ := RepBy.exists_repBy k
  refine ⟨_,D.rise r,?_⟩
  simp_rw [D.paint_photo r c c' m m']
  exact h.clear f r

variable {e : Crossing W} {m : X ⟶ Y}

include E in
lemma overcast (h : Dawn F) (px : IsPMat W.rays X) (py : IsPMat W.rays Y)
    (lamp : Lamp e m) (sh : Shoal e X) (onto : Quality.Onto m) (g : Gleam W Y' e.x e.y) :
    Overcast Y' e.x e.y := by
  filter_upwards [px.repr_high, py.repr_high, onto] with d kr kt epi
  obtain ⟨R,⟨r⟩⟩ := RepBy.exists_repBy kr
  obtain ⟨T,⟨t⟩⟩ := RepBy.exists_repBy kt
  change Snap X d R at r
  change Snap Y d T at t
  refine ⟨_,E.rise t,?_⟩

  have : IsSplitEpi (r.photo t m) := by unfold Snap.photo; infer_instance
  apply (darkQuality W).cancel (F.map (r.photo t m))
  obtain ⟨P,k⟩ := sh.shade d
  refine ⟨P,fun i a => ?_⟩
  obtain ⟨_,_,slice,⟨u⟩,cheap⟩ := k i a.g a.r
  obtain ⟨_,sum,off⟩ := slice.dark
  have z := lamp.dark u r r t (𝟙 _) sum off
  rw [(Γ X).map_id,r.send_id,Category.id_comp] at z
  dsimp only
  rw [E.flame_photo t lamp.gleam g.pal.crt g.xmark g.ymark, ← F.map_comp]
  exact (h.cheap ((z.map F).map _)).trans cheap

end Daybreak

namespace Pane.Law

variable {D : Type*} [Category* D] [Preadditive D] [Linear ℝ D] {A B T Z : D}
    {p : Pane T} {z : End T} {f : ℝ → ℝ → ℝ} {Ω : ℝ → ℝ → Prop}
    (h : p.Law Ω z f)
    {a : Tile} (u : a.Cell → ℝ)
    (read : ∀ x y, Ω x y → a.cell x y ∈ a.bright → u (a.cell x y) = f x y)

include h read

lemma interpolate :
    ∃ s : Finset ℝ,
      z = z * p.cells a a.brightᶜ +
        ∑ w ∈ s, w • p.cells a {c | c ∈ a.bright ∧ u c = w} := by
  refine ⟨Finset.univ.image u, h.eq ((h.mul (.cells h.covers a _)).add
    (.sum h.covers _ (fun w _ => (cells h.covers a _).smul w))) ?_⟩
  intro x y k
  simp only [Set.mem_compl_iff,_root_.Set.mem_ofPred_eq]
  by_cases e : a.cell x y ∈ a.bright
  · rw [lamp_neg (not_not.mpr e),mul_zero,zero_add,
      Finset.sum_eq_single_of_mem _ (Finset.mem_image_of_mem u (Finset.mem_univ (a.cell x y))),
      lamp_pos ⟨e,rfl⟩,mul_one,read x y k e]
    intro w _ n
    rw [lamp_neg (fun k => n k.2.symm),mul_zero]
  · rw [lamp_pos e,mul_one, Finset.sum_eq_zero,add_zero]
    intro w _
    rw [lamp_neg (fun k => e k.1),mul_zero]

lemma divides {δ : A ⟶ Z} {v : A ⟶ T} {q : T ⟶ B}
    (dark : Divides δ (v ≫ (p.cells a a.brightᶜ).coeHom))
    (color : ∀ w, Divides δ (v ≫ (p.cells a {c | c ∈ a.bright ∧ u c = w}).coeHom ≫ q)) :
    Divides δ (v ≫ z.coeHom ≫ q) := by
  obtain ⟨s,k⟩ := h.interpolate u read
  rw [k,End.coeHom_add,End.coeHom_mul,Preadditive.add_comp,Preadditive.comp_add]
  apply Divides.add
  · rw [Category.assoc,← Category.assoc]
    exact dark.post _
  · rw [End.coeHom_sum,Preadditive.sum_comp,Preadditive.comp_sum]
    refine Divides.sum s (fun w _ => ?_)
    rw [End.coeHom_smul,Linear.smul_comp, Linear.comp_smul]
    exact (color w).smul _

end Pane.Law

private lemma through_after
    {P Q : Type*} [Category* P] [Preadditive P] [Category* Q] [Preadditive Q]
    (G : P ⥤ Q) [G.Additive]
    {A B T Z : P} {i : B ⟶ T} (h : IsSplitMono i)
    {δ : A ⟶ Z} {v : A ⟶ T} {S : Q} {f : G.obj T ⟶ S}
    (e : G.map i ≫ f = 0)
    (k : ∀ j : T ⟶ T, i ≫ j = 0 → Divides δ (v ≫ j)) :
    Divides (G.map δ) (G.map v ≫ f) := by
  obtain ⟨⟨⟨j,m⟩⟩⟩ := h
  refine Divides.residual _ (G.map j) _ ?_ e
  rw [← G.map_id,← G.map_comp,← G.map_sub,← G.map_comp]
  refine (k _ ?_).map G
  rw [Preadditive.comp_sub,Category.comp_id,← Category.assoc,m,
    Category.id_comp,sub_self]

namespace Lamp

variable {e : Crossing W} {m : X ⟶ Y}

/-- Pass the obstruction estimate to an arbitrary observer.
Here `v` is the observed increase/mark map, and `post` links the
marked snapshots. -/
lemma obstruction (lamp : Lamp e m)
    (r : Snap X d R) (s : Snap X b S) (t : Snap Y b T)
    {f : Cut W.P} (inc : d ⟶ b) (le : d + e.pay f ≤ b)
    (mono : IsSplitMono (s.photo t m))
    {i : W.α} {g : Ticks} {N : ℝ} {φ : ℝ → ℝ} (pay : e.Buys f i g N φ)
    {q} (slice : Slice e i g N q)
    (float : Float X d (e.seamCut q) Z)
    {A : Type*} [Category* A] [Preadditive A] [Linear ℝ A]
    (G : W.vp ⥤ A) [G.Additive]
    {B : A} {p : Pane B} {z : End B} (rule : p.Law (e.when i) z (fun x y => φ (x-y)))
    {v : G.obj R ⟶ B} (post : G.obj T ⟶ B) (kill : B ⟶ B)
    (cells : ∀ a u, v ≫ (p.cells a u).coeHom =
      G.map (r.send s ((Γ X).map inc) ≫ s.photo t m ≫
        t.photo t (flame Y e.x e.y a u)) ≫ post)
    (dead : G.map (s.photo t m) ≫ post ≫ kill = 0) :
    Divides (G.map (float.send r)) (v ≫ z.coeHom ≫ kill) := by
  obtain ⟨a,rfl,rfl,u,h,k⟩ := slice.read pay
  refine rule.divides u h ?_ (fun w => ?_)
  · obtain ⟨_,sum,off⟩ := slice.dark
    rw [cells]
    exact ((lamp.dark float r s t inc sum off).map G).post post
  · obtain ⟨_,_,key⟩ := k w
    rw [← Category.assoc,cells,Category.assoc]
    refine through_after G mono dead (fun j hk => ?_)
    rw [Category.assoc,Category.assoc]
    exact lamp.exposed float r s t inc le key hk

end Lamp

namespace Daybreak

variable (D : Daybreak F X X') (E : Daybreak F Y Y')
    {e : Crossing W} {m : X ⟶ Y} {m' : X' ⟶ Y'}

lemma sounding (sync : D.NatRel E m m') (h : Dawn F)
    (sun : Sunlit Y') (w : Watches Y' e.x e.y)
    (lamp : Lamp e m) (sh : Shoal e X)
    (f : Cut W.P) (r : Snap X d R) (s : Snap X (d + e.pay f) S)
    (p : Crossing.Post (d + e.pay f) m) : Sounding m' e f d := by
  obtain ⟨T,t,mono⟩ := post_snap p s
  let b := d + (e.pay f).val
  let inc : d ⟶ b := homOfLE (le_add_of_nonneg_right (e.pay f).property)
  let r₀ : Sample X' d (F.obj R) := D.rise r
  let s₀ : Sample X' b (F.obj S) := D.rise s
  let t₀ : Sample Y' b (F.obj T) := E.rise t
  obtain ⟨P,k⟩ := sh.shade d
  have m₀ : F.map (s.photo t m) = s₀.send t₀ ((Γmap m').app b) :=
    (D.natural E s sync t).symm
  refine ⟨sun,w,⟨_,⟨r₀⟩⟩,⟨_,⟨s₀⟩⟩,⟨_,⟨t₀⟩⟩,?_,P,?_⟩
  · have : Mono ((Γmap m').app b) :=
      (s₀.rel_send t₀ _).mono.mpr (by rw [← m₀]; infer_instance)
    exact Obj.splitMono s₀.represented t₀.represented _
  intro R' S' T' r' s' t' i g N φ z q pay law kill
  obtain ⟨_,_,slice,⟨u⟩,cheap⟩ := k i g N
  rw [← Ban.arrowRank_pre_iso (finite_eval ..) (finite_eval ..) (r₀.shot r' i (𝟙 _)),
    ← Category.assoc, ← r₀.shot_comp,Category.id_comp]
  refine le_trans (h.cheap (lamp.obstruction r s t inc le_rfl mono pay slice u (F ⋙ W.arch.eval i)
    law (t₀.shot t' i (𝟙 _)) _ ?_ ?_)) cheap
  · intro a c
    rw [Sunlit.pane,sun.crt.cells,CategoryTheory.Functor.comp_map F,F.map_comp,F.map_comp,m₀,
      ← D.rise_map, ← E.flame_photo t lamp.gleam sun.crt w.xmark w.ymark,Snap.photo,Snap.photo,
      ← RepBy.send_comp,← RepBy.send_comp]
    rw [Sample.shot,Sample.shot,← Functor.map_comp,← Functor.map_comp,← RepBy.send_comp,
      ← RepBy.send_comp,sound,Category.assoc,Category.comp_id]
  · rw [CategoryTheory.Functor.comp_map,m₀]
    change s₀.shot t₀ i ((Γmap m').app b) ≫ _ = 0
    rw [← Category.assoc,← s₀.shot_comp,Category.comp_id,
      ← Category.id_comp ((Γmap m').app b),s₀.shot_comp s',Category.assoc,kill,comp_zero]

end Daybreak
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
