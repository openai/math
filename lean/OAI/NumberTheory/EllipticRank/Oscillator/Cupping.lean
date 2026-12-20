module
public import OAI.NumberTheory.EllipticRank.Oscillator.WindowCut
public import OAI.NumberTheory.RankCircuits.Rocket.Screen

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Cipher.Strip
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

open Archive Tunnel Playbill Crystal.Deck
set_option linter.unusedSectionVars false

variable [PlaceAPI] [Rails] {z : Archive} [z.Ukulele] [z.Printer] [z.Weld] [z.Airtime]
  {s : Slot} (l : Low s)
  {B : NSA.Obj.{0}} {S : Strip z.E B} {x : Packet z.E ⟶ᵢ B}

lemma shadow
    {d : z.k.Iris → HPerm (Packet z.E)}
    {r} (film : z.Sticker (s:=s) r (fun i => tail (d i)))
    (h : IPred Bit)
    (read : ∀ i : z.k.Iris, z.Stop s i.p → Terse (d i) ∧ ∀ a,
      partialCodon z.E h (d i a) = partialCodon z.E h a) :
    r (z.onto l (z.shadowMT h)) = z.onto l (z.shadowMT h) := by
  have sh : z.Filmed l (partialCodon z.E h) (std true) (z.shadowCast h) (Printer.mask h) :=
    ⟨by brief,z.shadowCast_apply h,z.exposed_shadowMT l h,
      fun _ s hp t => z.songbook.shadow h t (s.2 rfl) hp⟩
  exact film.film sh sh.records sh.exposed
    (fun q => ∀ a, partialCodon z.E h (q a) = partialCodon z.E h a)
    (fun _ t e b => z.songbook.shadow h b e (t.mono z.songbook.includes))
    preserve_exact (fun _ _ j => by rw [tail_tile])
    (fun i h _ _ => ⟨d i,(read i h).1,(read i h).2,fun a _ _ => tail_seen a⟩)

variable {p : HPerm (Cell z.E)} {q d : HPerm (Packet z.E)} {i : Mask}
  {L R : Chart z.E}

lemma into_Admit (t : Terse L)
    (k : ∀ a b c, x (L a b c) = x c) : z.Admit x (std false) L := by
  intro a b
  refine ⟨z.songbook.capture _ (by brief),?_⟩
  standardize with k
  exact ⟨fun _ _ => by rw [k,k],fun _ => k _ _⟩

lemma focus (h : Spliced S x p d i q L R) :
    z.Focus (z.shortFilm (z.penRay x)) q L R
      (z.k.pm (tail d) * S.mat i * z.k.pm (steer p)⁻¹) := by
  intro a b m
  refine ⟨?_,by rw [shortFilm_eq,shortFilm_eq]⟩
  rw [NF.mul_pm_apply] at m
  obtain ⟨a,rfl⟩ : ∃ a', tail d a' = a := by standardize; exact Equiv.surjective _ a
  rw [NF.pm_mul_apply] at m
  rw [h.2.2 _ _ m,show steer p ((steer p)⁻¹ b) = b by standardize; cases b; simp]

/-- Simultaneous unveiling through each cell matrix. -/
theorem unveil
    {P : Irises z.E ⟶ᵢ HPerm (Cell z.E)}
    {g} (stick : z.Sticker (s:=s) g (fun i => steer (P i)))
    (read : ∀ i : z.k.Iris, z.Stop s i.p → Terse (P i) ∧ S.CanRead x (P i))
    (tb : Terse B) (ts : Terse S) (tx : Terse x) :
    ∃ r : (z.Pool s).Aut,
      r (z.onto l (z.shadowMT S.hide)) = z.onto l (z.shadowMT S.hide) ∧
      ∀ i, (r * z.poolAct s (S.mat i) * g⁻¹) (z.onto l (z.ray x)) = z.onto l (z.ray (S.cell i)) := by
  have td (i : z.k.Iris) (h : z.Stop s i.p) : Terse (S.tape x (P i)) := by
    brief [(read i h).1]
  obtain ⟨r,t⟩ : ∃ r, z.Sticker (s:=s) r (fun i => tail (S.tape x (P i))) := by
    let f : Rally z.E := opack fun i => tail (S.tape x (P i))
    have e (i : z.k.Iris) : f i = tail (S.tape x (P i)) := by standardize; rfl
    exact ⟨_,by simpa only [e] using z.sticker_rally l f⟩
  refine ⟨r,shadow l t _ (fun i h => ⟨td i h,(read i h).2.tape.hides⟩),fun i => ?_⟩
  have b := (t.badge.mul (z.badge_poolAct l (S.varnish i))).mul stick.inv.badge
  have ex := z.exposed_ray l x
  have ey := z.exposed_ray l (S.cell i)
  by_cases hit : ∃ j : z.k.Iris, z.Stop s j.p
  swap
  · exact b.cast ex ey (fun j h => (hit ⟨j,h⟩).elim) (fun j h => (hit ⟨j,h⟩).elim)
  obtain ⟨j,h⟩ := hit
  obtain ⟨q,tq,w⟩ := (read j h).2.tape.code tb ts tx i
  have m : Sends q x (S.cell i) := by
    standardize with w; exact fun a b => by rw [w,w]
  refine b.film (filmedRay (by brief) ex) (recordsRay _) ey
    (fun _ _ => ((sleek_play _).left_pm _).right_pm _)
    (coincidesRay (by brief) (by brief) _ (tq.mono z.songbook.includes) m) ?_
  intro j h
  obtain ⟨tp,r⟩ := read j h
  obtain ⟨L,R,tL,tR,s⟩ := r.tape.splice tb ts tx (td j h) tp tq i w
  exact ⟨L,R,into_Admit tL s.1,into_Admit tR s.2.1,focus s⟩

end OAI.NumberTheory.RankCircuits.Cipher.Strip
