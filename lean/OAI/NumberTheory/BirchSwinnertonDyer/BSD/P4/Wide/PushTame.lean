module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.PushNat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys.Preserves

/-!
## Tameness of pushes

Transport by an additive functor that preserves tame estimates.

When pushing a map, maximal allowance may grow. To establish ordinary
estimates on the actions at all moderate allowed endpoints we assume
tame frames and an explicit tame fee on the original map.
-/

@[expose] public section
noncomputable section

universe v v' u₀ u'

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P4.Wide

variable {V I : Type}
variable {C : Type u₀} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable {T : TameSys C} {S : TameSys D} {h : V → ℝ} {u : I → ℝ}

variable (p : T.Preserves S F) (q : T.Preserves S G)
include p

namespace Band

variable {X Y : I → Band C} {A : ∀ i, (X i).Frame} {B : ∀ i, (Y i).Frame}
variable (xf : ∀ i, (X i).CanPush F) (yf : ∀ i, (Y i).CanPush F)
  (xg : ∀ i, (X i).CanPush G)

theorem Test.push (hX : Test T u X) : Test S u (fun i => (X i).push F (xf i)) where
  B mk ml := p.obj (hX.B mk ml)
  tr mk ml mk' ml' hk hl := p.map (hX.B mk ml) (hX.B mk' ml') (hX.tr mk ml mk' ml' hk hl)


theorem Frame.Test.push (hA : Frame.Test T u A) :
    Frame.Test S u (fun i => (A i).push F) where
  obj := hA.obj.push p _
  split mk ml mm hk hl :=
    have hs := hA.split mk ml mm hk hl
    ⟨p.map (hA.obj.B mk mm) (hA.obj.B ml mm) hs.r,
     p.map (hA.obj.B mk ml) (hA.obj.B mk mm) hs.s⟩

theorem Tame.push (hX : Tame T u X) : Tame S u (fun i => (X i).push F (xf i)) :=
  fun _ _ r e => (hX r e).push p _

theorem Frame.Tame.push (hA : Frame.Tame T u A) :
    Frame.Tame S u (fun i => (A i).push F) :=
  fun _ _ r e => (hA r e).push p


variable [S.Law]
variable {m : ∀ i, X i ⟶ Y i} {t : I → Toll}

theorem MapTest.push (hm : MapTest T u m) (hA : Frame.Tame T u A) (hB : Frame.Tame T u B)
    (ht : Toll.Test u t) (em : ∀ i, (m i).Fits (t i)) :
    MapTest S u (fun i => (m i).push F (xf i) (yf i)) :=
  of_toll (hA.push p) (hB.push p) ht (fun i => (em i).push F _ _) fun mk ml =>
    (p.map (hA.obj.here.B mk ml) (hB.obj.here.B (ht.edge mk) (ht.edge ml))
      (hm.app mk ml (ht.edge mk) (ht.edge ml) (fun i => em i _) (fun i => em i _))).congr
        fun _ => (Hom.push_app ..).symm

theorem MapTame.push (hm : MapTame T u m) (hA : Frame.Tame T u A) (hB : Frame.Tame T u B)
    (ht : Toll.Tame u t) (em : ∀ i, (m i).Fits (t i)) :
    MapTame S u (fun i => (m i).push F (xf i) (yf i)) :=
  fun _ _ r e => (hm r e).push p _ _
    ((hA.reindex r).mono e) ((hB.reindex r).mono e) (ht r e) (fun _ => em _)


include q

theorem MapTest.pushNat {α : I → (F ⟶ G)}
    (hA : Frame.Tame T u A)
    (ha : ∀ {Z}, T.GoodObj u Z → S.GoodMap u (fun i => (α i).app (Z i))) :
    MapTest S u (fun i => pushNat (α i) (xf i) (xg i)) :=
  of_strict (hA.push p) (hA.push q) (fun _ => pushNat_fits _ _ _) fun mk ml =>
    (ha (hA.obj.here.B mk ml)).congr fun _ => (pushNat_app ..).symm

theorem MapTame.pushNat {α : I → (F ⟶ G)}
    (hA : Frame.Tame T u A)
    (ha : ∀ {J : Type} {w : J → ℝ} (r : J → I), Poly w (fun j => u (r j)) →
      ∀ {Z}, T.GoodObj w Z → S.GoodMap w (fun j => (α (r j)).app (Z j))) :
    MapTame S u (fun i => pushNat (α i) (xf i) (xg i)) :=
  fun _ _ r e => MapTest.pushNat p q _ _ ((hA.reindex r).mono e) (ha r e)

end Band


variable {X Y : I → Wide V C} {A : ∀ i, (X i).Frame} {B : ∀ i, (Y i).Frame}
variable (xf : ∀ i, (X i).CanPush F) (yf : ∀ i, (Y i).CanPush F)
  (xg : ∀ i, (X i).CanPush G)

theorem Test.push (hX : Test T h u X) : Test S h u (fun i => (X i).push F (xf i)) where
  ceil := hX.ceil
  floor := hX.floor
  E ma ha := p.obj (hX.E ma ha)
  band mv := (hX.band mv).push p _
  inc ma mb ha ab := p.map (hX.E ma ha) (hX.E mb (fun i => (ha i).mono (ab i)))
    (hX.inc ma mb ha ab)
  read mv ma mk ml ha hk := p.map (hX.E ma ha) ((hX.band mv).B mk ml)
    (hX.read mv ma mk ml ha hk)

theorem Frame.Test.push (hA : Frame.Test T h u A) :
    Frame.Test S h u (fun i => (A i).push F) where
  obj := hA.obj.push p _
  band mv := (hA.band mv).push p
  bump {v} _ _ mv ma mb ha ab :=
    have gb := hA.obj.E mb (fun i => (ha i).mono (ab i).le)
    have hs := hA.bump mv ma mb ha ab
    ⟨p.map gb (hA.obj.E ma ha) hs.r,
     p.map ((hA.obj.band mv).B (mb.eval v).neg (ma.eval v).neg) gb hs.s⟩
  detect {v} _ _ mv ma mb ha hb ab := p.map
    ((hA.obj.band mv).B (mb.eval v).neg (ma.eval v).neg) (hA.obj.E mb hb)
    (hA.detect mv ma mb ha hb ab)


theorem Tame.push (hX : Tame T h u X) : Tame S h u (fun i => (X i).push F (xf i)) :=
  fun _ _ r e => (hX r e).push p _

theorem Frame.Tame.push (hA : Frame.Tame T h u A) :
    Frame.Tame S h u (fun i => (A i).push F) :=
  fun _ _ r e => (hA r e).push p

variable [Nontrivial V] [S.Law]
variable {m : ∀ i, X i ⟶ Y i} {t : I → Fee V}

theorem MapTest.push (hm : MapTest T h u m) (hA : Frame.Tame T h u A) (hB : Frame.Tame T h u B)
    (ht : Fee.Test h u t) (em : ∀ i, (m i).Fits (t i)) :
    MapTest S h u (fun i => (m i).push F (xf i) (yf i)) :=
  let v := Classical.arbitrary V
  have mv := Moderate.const u (h v)
  of_band (hA.push p) (hB.push p) ht (fun i => (em i).push F _ _) v
    ((hm.localMap mv).push p _ _ (hA.band mv) (hB.band mv) (ht.toll mv) (fun i => em i v))

theorem MapTame.push (hm : MapTame T h u m) (hA : Frame.Tame T h u A) (hB : Frame.Tame T h u B)
    (ht : Fee.Tame h u t) (em : ∀ i, (m i).Fits (t i)) :
    MapTame S h u (fun i => (m i).push F (xf i) (yf i)) :=
  fun _ _ r e => (hm r e).push p _ _
    ((hA.reindex r).mono e) ((hB.reindex r).mono e) (ht r e) (fun _ => em _)

include q

theorem MapTest.pushNat {α : I → (F ⟶ G)}
    (hA : Frame.Tame T h u A)
    (ha : ∀ {Z}, T.GoodObj u Z → S.GoodMap u (fun i => (α i).app (Z i))) :
    MapTest S h u (fun i => pushNat (α i) (xf i) (xg i)) :=
  of_strict (hA.push p) (hA.push q) (fun _ => pushNat_fits _ _ _) (Moderate.const _ 0)
    fun ma _ hx _ => (ha (hA.obj.here.E ma hx)).congr fun _ => (pushNat_onE ..).symm

theorem MapTame.pushNat {α : I → (F ⟶ G)}
    (hA : Frame.Tame T h u A)
    (ha : ∀ {J : Type} {w : J → ℝ} (r : J → I), Poly w (fun j => u (r j)) →
      ∀ {Z}, T.GoodObj w Z → S.GoodMap w (fun j => (α (r j)).app (Z j))) :
    MapTame S h u (fun i => pushNat (α i) (xf i) (xg i)) :=
  fun _ _ r e => MapTest.pushNat p q _ _ ((hA.reindex r).mono e) (ha r e)

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
