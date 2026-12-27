module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.InkTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.StationSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PMor.Absorb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Narrow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.StationExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize

/-!
# Delayed and marked delayed transfers
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat Filter

namespace Proof

variable [LinearOrder ι] [Preadditive C] [FDel C] [HasFiniteBiproducts C]
variable {r k : ℤ} {ℓ : ℝ} {bw : ι → ℝ}

section

variable (A B : Sample p) (X : Subtype p ⥤ C)

omit [LinearOrder ι] [HasFiniteBiproducts C] in
lemma del_low {U V : C} (f : U ⟶ V) : ∀ᶠ a in atBot, Del a f :=
  let ⟨_,h⟩ := exists_del f
  (eventually_le_atBot _).mono (fun _ => h.mono)

lemma endpoint_cost (r k : ℤ) (t : ℝ) :
    ∃ D : ℝ, ∀ g : PMor k ((A.cochain r).obj X) ((B.cochain r).obj X),
      EntriesDelayed g D → g.Delayed t := by
  let c := (simplex A.block).offset r
  let d := (simplex B.block).offset r
  have hl : ∀ᶠ a in atBot, ∀ s, Del a (c.π (A.stars ⋙ X) (c.deg s) s) :=
    eventually_all.mpr fun _ => del_low _
  have hr : ∀ᶠ a in atBot, ∀ s, Del a (d.ι (B.stars ⋙ X) (d.deg s) s) :=
    eventually_all.mpr fun _ => del_low _
  obtain ⟨a,l,r'⟩ := (hl.and hr).exists
  refine ⟨t-a-a,fun g h n => ?_⟩
  let f : (c.cochain (A.stars ⋙ X)).X n ⟶ (d.cochain (B.stars ⋙ X)).X n := g.f n
  change Del t f
  let := Fintype.ofFinite {s // c.deg s = n}
  let := Fintype.ofFinite {s // d.deg s = n}
  rw [← Category.id_comp f, ← c.sum_π_ι', ← Category.comp_id f, ← d.sum_π_ι',
    Preadditive.sum_comp]
  apply Del.sum
  rintro ⟨s,hs⟩ _
  rw [Category.assoc]
  have ds : Del a (c.π (A.stars ⋙ X) n s) := hs ▸ l s
  refine ds.comp_of_le (b:=t-a) ?_ (by linarith)
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  apply Del.sum
  rintro ⟨u,hu⟩ _
  have du : Del a (d.ι (B.stars ⋙ X) n u) := hu ▸ r' u
  rw [← Category.assoc f, ← Category.assoc]
  exact (h n s u).comp_of_le du (by linarith)

end

variable [HasFastSums C] [HasFastSplitting C]

omit [HasFiniteBiproducts C] in
lemma has_view (hp : Habitat b p) {X : Subtype p ⥤ C} (x : FastPlacid X)
    {A B} (j : Join A B) : Nonempty (j.View X) :=
  ⟨⟨fun _ => (Reading.exists_precise hp x _).choose⟩⟩

variable {X : Subtype b.Valid ⥤ C}
section plain
variable (x : Fast13 X ℓ bw)
variable {A B : Sample b.Valid}
variable (size : k - r + 2 ≤ A.block.card)

private def plain (x : Fast13 X ℓ bw) (size : k - r + 2 ≤ A.block.card)
    (B : Sample b.Valid) (w : Weight) :
    Mission X A B r k :=
  ⟨⟨_,(Domain.long b).habitat⟩, x.fastPlacid, ℓ, bw,
   Decor.all _, Decor.detects_all, Decor.insert_all x, w, size⟩

include x size

lemma large_iso : LargeIso A ℓ bw r (HPartial.of k) X := by
  intro B j l
  have hp := (Domain.long b).habitat
  obtain ⟨w,h⟩ := Weight.exists_fits hp j
  obtain ⟨R⟩ := has_view hp x.fastPlacid j
  let S : (plain x size B w).Stop := ⟨j,R,l,h⟩
  exact ⟨R,S.isIso_source (fun _ _ => Decor.bridge_all x.fastPlacid _)⟩

lemma run_eq (σ : Station A ℓ bw) {j : Join A B}
    (l : σ.likes j) (R : j.View X) {g} (v : R.Via (r:=r) (k:=k) g) :
    g.classOf = (σ.split (large_iso x size)).run B :=
  let ⟨f,e,q⟩ := v
  q.trans (σ.split_compute _ l R j.refl f e).symm

end plain

theorem split (x : Fast13 X ℓ bw) (A : Sample b.Valid) (firm : A.test.val.Firm ℓ bw)
    (r k : ℤ) (size : k - r + 2 ≤ A.block.card) :
    ∃ s : Splitting (Sample.tower r X ⋙ HPartial.of k) A,
      ∀ (B : Sample b.Valid) t, ∃ g : PMor k ((A.cochain r).obj X) ((B.cochain r).obj X),
        g.classOf = s.run B ∧ g.Delayed t := by
  obtain ⟨σ⟩ := Station.nonempty_long A firm
  refine ⟨σ.split (large_iso x size), ?_⟩
  intro B t
  have hp := (Domain.long b).habitat
  obtain ⟨D,cost⟩ := endpoint_cost A B X r k t
  obtain ⟨w,d,gap,fits⟩ := Weight.exists_gap hp A B D
  obtain ⟨j,l,f⟩ := σ.exists_forward B d
  obtain ⟨R⟩ := has_view hp x.fastPlacid j
  let S : (plain x size B w).Stop := ⟨j,R,σ.large l,fits j f⟩
  have move : S.Move S := ⟨fun _ => le_rfl, fun _ _ => Decor.bridge_all x.fastPlacid _⟩
  obtain ⟨g,v,e,_⟩ := Mission.tower (fun _ => S) rfl (fun _ _ => move) gap
  exact ⟨g,run_eq x size σ l R v,cost g e⟩

lemma run_short (x : Fast13 X ℓ bw) (hp : Stage b ℓ p)
    {A B : Sample p} (σ : Station (A.relax hp.valid) ℓ bw)
    (size : k - r + 2 ≤ (A.relax hp.valid).block.card)
    {j : Join A B} (l : σ.likes (j.relax hp.valid))
    (R : j.View ((restrict hp.valid).obj X)) {g} (v : R.Via (r:=r) (k:=k) g) :
    g.classOf = (σ.split (large_iso x size)).run (B.relax hp.valid) := by
  obtain ⟨S⟩ := has_view (Domain.long b).habitat x.fastPlacid (j.relax hp.valid)
  refine run_eq x size σ l S ?_
  obtain ⟨f,e,q⟩ := v
  have k' := x.fastPlacid.placid.toSubdivision
  refine ⟨f ≫ (HPartial.of k).map (R.up hp.domain.habitat k' hp.valid S r), ?_, ?_⟩
  · erw [Category.assoc, ← Functor.map_comp, Join.View.up_source]
    exact e
  · erw [Category.assoc, ← Functor.map_comp, Join.View.up_target]
    exact q

lemma decor_split (x : Fast13 X ℓ bw)
    (hp : Stage b ℓ p) (d : Decor ((restrict hp.valid).obj X)) (hd : d.Tests ℓ bw)
    (A : Sample p) (firm : A.test.val.Firm ℓ bw)
    (r k : ℤ) (size : k - r + 2 ≤ A.block.card) :
    ∃ s : Splitting (Sample.tower r X ⋙ HPartial.of k) (A.relax hp.valid),
      ∀ (B : Sample p) t, ∃ g : PMor k ((A.cochain r).obj ((restrict hp.valid).obj X))
          ((B.cochain r).obj ((restrict hp.valid).obj X)),
        g.classOf = s.run (B.relax hp.valid) ∧ g.Delayed t ∧ d.Marked g := by
  obtain ⟨σ⟩ := Station.nonempty_long (A.relax hp.valid) firm
  refine ⟨σ.split (large_iso x (A:=A.relax hp.valid) size), ?_⟩
  intro B t
  have hab := hp.domain.habitat
  let Y := (restrict hp.valid).obj X
  have y : FastPlacid Y := x.fastPlacid.restrict hp.valid
  obtain ⟨D,cost⟩ := endpoint_cost A B Y r k t
  obtain ⟨w,a,gap,fits⟩ := Weight.exists_gap hab A B D
  obtain ⟨j,l,h,f,fade⟩ := σ.sent (B.relax hp.valid) a (Mission.steps B)
  let n i := (j i).narrow hp (h i)
  have fw i : (n i).Forward a := fun _ _ g => f i g
  let M : Mission Y A B r k :=
    ⟨⟨_,hab⟩,y,ℓ,bw,d,hd.detects,hd.insert,w,size⟩
  let S (i) : M.Stop :=
    ⟨n i,(has_view hab y (n i)).some,(j i).large_narrow hp (h i), fits _ (fw i)⟩
  have move i (le : i < Mission.steps B) : (S i).Move (S (i+1)) := by
    have k := (j i).fade_narrow hp (h i) (h (i+1)) (fade i le)
    exact ⟨k.step,fun z s => Decor.bridge_fade hab y hd.detects hd.patches (k z s)⟩
  obtain ⟨g,v,e,m⟩ := Mission.tower S rfl move gap
  exact ⟨g,run_short x hp σ size (j:=(S (Mission.steps B)).j) l _ v,cost g e,m⟩

end Proof

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
